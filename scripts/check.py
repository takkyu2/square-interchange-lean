#!/usr/bin/env python3
"""Build and audit the proof once, or verify the release manifest offline."""

from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import heapq
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
JOBS = int(os.environ.get("JOBS", "2"))
AX = ["propext", "Classical.choice", "Quot.sound"]
REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
PUBLICATION = Path("Toth/Publication.lean")
GOALS = [
    ("Toth.no_infinite_cycles", "TothConjecture", Path("Solution.lean")),
    ("Toth.ioffe_toth_eq10", "IoffeTothEq10", PUBLICATION),
    ("Toth.vanishing_long_cycle_mass", "VanishingLongCycleMass", PUBLICATION),
    ("Toth.model_faithfulness", "ModelFaithfulness", PUBLICATION),
]
TARGETS = [name for name, _, _ in GOALS]
STATEMENTS = [f"theorem {name.split('.')[1]} : {prop} := by sorry" for name, prop, _ in GOALS]
INHERITED_SHA256 = "30d0a2340df7651638738dbb81555cf9308db1af80f71bcb602b6765cfdb41a1"
BAN = re.compile(r"\b(sorry|admit|axiom|axioms|native_decide|implemented_by|extern|sorryAx|"
                 r"ofReduceBool|ofReduceNat|unsafe|run_tac|run_cmd|elab|macro|opaque|partial|"
                 r"set_heartbeats|compiler_ignore|trustCompiler|debug_skipKernelTC)\b")


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def read(file):
    return Path(file).read_text(encoding="utf-8")


def imports(code):
    return re.findall(r"^(?:public )?import (\S+)", code, re.M)


def load_json(path):
    def unique(pairs):
        out = {}
        for key, value in pairs:
            require(key not in out, f"Duplicate key in {path}: {key}")
            out[key] = value
        return out
    return json.loads(read(path), object_pairs_hook=unique)


def check_metadata(cfg):
    """Check the Palomar person records and our fixed CFF layout without a YAML dependency."""
    meta = load_json("formalization.yaml")
    project = meta["project"]
    person = {"name": "Kou Misaki", "github": "takkyu2", "orcid": "0009-0002-7439-7066"}
    require(meta["version"] == "v0.4" and project["license"] == "Apache-2.0"
            and project["authors"] == [person]
            and project["responsible_maintainers"] == [person["name"]], "Unexpected project metadata")
    require(meta["alignment"] == {"targets": cfg["theorem_names"]}, "Comparator target mismatch")
    methods = meta["automation"]["methods"]
    require(len(methods) == 1 and methods[0].get("method") == "agent" and methods[0].get("framework") == "OpenAI Codex" and methods[0].get("tool_setup") and methods[0].get("prompting_notes"), "Unexpected automation metadata")
    proof, *references = meta["sources"]
    require(proof["title"] == project["name"] and proof["authors"] == project["authors"]
            and proof["type"] == "original-proof" and proof["relationship"] == "other",
            "Unexpected proof provenance")
    require(len(references) == 2 and all(
        ref["relationship"] == "background" and ref["type"] == "paper"
        and ref["authors"] and all(isinstance(a, str) and a.strip() for a in ref["authors"])
        for ref in references), "Invalid background references")
    require(meta["review"]["status"] == "self-assessed", "Unexpected review status")
    status = meta["status"]
    require(status["sorry_count"] == status["sorry_in_definitions"] == 0 and status["axioms"] == AX,
            "Proof metadata mismatch")
    results = status["main_results"]
    require(len(results) == len(GOALS), "Wrong number of main results")
    for result, (name, _, path) in zip(results, GOALS):
        require(result["declaration"] == name and result["file"] == str(path)
                and result["comparator_config"] == "comparator.json"
                and result["sorry_count"] == 0 and result["axioms"] == AX
                and result["literature_dependencies"] == [], f"Result metadata mismatch for {name}")
    given, family = person["name"].split()
    header, _, keywords = read("CITATION.cff").partition("keywords:\n")
    require(header.splitlines() == [
        "cff-version: 1.2.0", 'message: "If you use this Lean 4 formalization, please cite it using these metadata."',
        f'title: "{project["name"]} (Lean 4 Formalization)"', "type: software", "authors:",
        f"  - family-names: {family}", f"    given-names: {given}", '    affiliation: "Sakana AI"',
        f'    orcid: "https://orcid.org/{person["orcid"]}"',
        'repository-code: "https://github.com/takkyu2/square-interchange-lean"',
        f'license: {project["license"]}'], "CITATION.cff does not match formalization.yaml")
    terms = keywords.splitlines()
    require(all(t.startswith("  - ") and t[4:].strip() for t in terms)
            and {"  - Lean 4", "  - random interchange process", "  - square lattice"} <= set(terms),
            "Invalid citation keywords")


def release_files():
    for folder, subdirs, filenames in os.walk("."):
        subdirs[:] = sorted(d for d in subdirs if d not in (".lake", ".git"))
        for d in subdirs:
            require(not Path(folder, d).is_symlink(), f"Directory symlink at {folder}/{d}")
        for name in sorted(filenames):
            if name == ".git":
                continue
            path = Path(folder, name)
            require(path.is_file() and not path.is_symlink(), f"Unexpected file type at {path}")
            yield path


def audit():
    require(1 <= JOBS <= 2, "Invalid number of workers")
    require(read("lean-toolchain").strip() == "leanprover/lean4:v4.36.0", "Unexpected toolchain")
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    require(version.startswith("Lean (version 4.36.0,"), version)
    print(version, flush=True)
    require("commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in version, "Unexpected Lean revision")
    require(hashlib.sha256(Path("lakefile.toml").read_bytes()).hexdigest() ==
            "a71e2a05f8dbc337e15477e1d8fda6ec1f2c28c991bf50819ca8583ae0ca926e",
            "Unexpected build settings")
    require(hashlib.sha256(Path("lake-manifest.json").read_bytes()).hexdigest() ==
            "1f443c43c26ffcd674d604fa11bd8e513b70439d4665cc9679f16dffb9989251",
            "Unexpected package manifest")
    deps = load_json("lake-manifest.json")["packages"]
    require([(p["inputRev"], p["rev"]) for p in deps if p["name"] == "mathlib"] ==
            [("v4.36.0", REV)], "Unexpected Mathlib revision")
    for dep in deps:
        root = Path(".lake/packages", dep["name"])
        actual = subprocess.check_output(["git", "-C", root, "rev-parse", "HEAD"], text=True)
        require(actual.strip() == dep["rev"], f"Wrong revision in {root}")
        subprocess.run(["git", "-C", root, "diff", "--quiet", "HEAD", "--"], check=True)
        extra = subprocess.check_output(["git", "-C", root, "ls-files", "--others",
                                         "--exclude-standard", "--", "*.lean"])
        require(not extra, f"Untracked Lean sources in {root}")
    cfg = load_json("comparator.json")
    require(cfg == dict(challenge_module="Challenge", solution_module="Toth.Publication",
                        theorem_names=TARGETS, permitted_axioms=AX), "Unexpected comparator config")
    spec = read("Challenge.lean")
    require(len(spec.splitlines()) <= 1000 and Path("Challenge.lean").stat().st_size <= 102400,
            "Challenge too large")
    require(spec.startswith("module\n\npublic import Mathlib\n\n") and imports(spec) == ["Mathlib"],
            "Unexpected challenge imports")
    model = read("Toth/Model.lean").split("/-!", 1)[1].split("end Toth\n", 1)[0]
    header = "module\n\npublic import Mathlib\n\n/-!"
    original = header + model + STATEMENTS[0] + "\n\nend Toth\n"
    require(Path("Challenge.lean").read_bytes().startswith(original.encode("utf-8"))
            and hashlib.sha256(original.encode("utf-8")).hexdigest() ==
            "83761fcd2e2f09ee6cef41c80f5ff0e4c611047b91c7be055a9d6af1cfa5007b",
            "The initial model and plane statement must be unchanged")
    require(re.findall(r"^theorem .*", spec, re.M) == STATEMENTS and spec.count("sorry") == len(GOALS),
            "Only the four independent statements may contain placeholders")
    solution = read("Solution.lean")
    inventory = ["Toth." + t for t in re.findall(r"^theorem\s+(\w+)", solution, re.M)]
    for (name, prop, path), statement in zip(GOALS, STATEMENTS):
        require(read(path).count(statement.removesuffix(" by sorry")) == 1,
                f"Missing unconditional proof of {name} : {prop}")
    require(inventory and len(set(inventory)) == len(inventory), "Invalid solution inventory")
    require(re.findall(r"^#print axioms (\S+)$", read("Axioms.lean"), re.M) == inventory,
            "Update Axioms.lean")
    nodes = [Path("Challenge.lean"), Path("Solution.lean"), *sorted(Path("Toth").rglob("*.lean"))]
    files = [*nodes, Path("Axioms.lean"), Path("scripts/Interface.lean")]
    actual = set()
    total = 0
    sizes = {"comparator.json": 2**20, "lakefile.toml": 2**20, "lakefile.lean": 2**20,
             "LICENSE": 2**20, "formalization.yaml": 256 * 1024}
    require(Path("lakefile.toml").is_file() and not Path("lakefile.lean").exists(),
            "Expected only lakefile.toml")
    require(hashlib.sha256(Path("LICENSE").read_bytes()).hexdigest() ==
            "b40930bbcf80744c86c46a12bc9da056641d722716c378f5659b9e555ef833e1",
            "Unexpected Apache-2.0 text")
    check_metadata(cfg)
    for path in release_files():
        size = path.stat().st_size
        if path.name in sizes or path.name.startswith("lakefile."):
            require(size <= sizes.get(path.name, 2**20), f"Oversized {path}")
        total += size
        if path.suffix == ".lean":
            actual.add(path)
    print(f"Project size {total} bytes, {len(actual)} Lean files.", flush=True)
    require(total <= 500 * 2**20, "Project exceeds repository limit")
    require(len(actual) == 591 and actual == set(files), "Unexpected or missing Lean source")
    inherited_digest(files)
    graph = {}
    for p in files:
        code = read(p)
        require(not p.is_symlink() and code.startswith("module\n") and len(code.splitlines()) <= 10000,
                f"Module header, symlink or line limit: {p}")
        scan = re.sub(r"^#print axioms ", "", code, flags=re.M) if p == Path("Axioms.lean") else code
        if p == Path("Challenge.lean"):
            for statement in STATEMENTS:
                scan = scan.replace(statement, "", 1)
        match = BAN.search(scan)
        require(not match, f"Prohibited token in {p}: {match and match[0]}")
        if p not in nodes:
            continue
        deps = imports(code)
        if p == PUBLICATION:
            require(deps == ["Solution"], "The publication module must import only Solution")
        else:
            require(all(n == "Mathlib" or n.startswith(("Mathlib.", "Toth.")) for n in deps),
                    f"Forbidden import in {p}")
        graph[p] = {Path(n.replace(".", "/") + ".lean") for n in deps
                    if n == "Solution" or n.startswith("Toth.")}
    visited = {Path("Challenge.lean")}
    stack = [PUBLICATION]
    while stack:
        path = stack.pop()
        require(path in graph, f"Missing module {path}")
        if path not in visited:
            visited.add(path)
            stack.extend(graph[path])
    require(visited == set(graph), "Unreachable proof module")
    return graph, inventory, files


SUPPORT = tuple(map(Path, (
    ".gitignore", ".github/workflows/palomar-preflight.yml", "README.md", "CITATION.cff",
    "lean-toolchain", "lake-manifest.json", "lakefile.toml", "comparator.json", "LICENSE",
    "scripts/verify.sh", "scripts/check.py", "scripts/compare.sh", "formalization.yaml")))
RECORDS = {Path("docs/Verification.md"), Path("docs/verified.txt")}
RECORD_HASH = re.compile(rb"(?m)^repository-sha256  ([0-9a-f]{64})$")


def manifest(paths, *, normalize=False):
    """Hash raw bytes in path order. Only the two records carry the digest of their own tree."""
    rows = []
    for path in sorted(paths, key=lambda p: p.as_posix()):
        raw = path.read_bytes()
        if normalize and path in RECORDS:
            raw, count = RECORD_HASH.subn(b"repository-sha256  " + b"0" * 64, raw)
            require(count == 1, f"Expected one repository digest in {path}")
        rows.append(f"{hashlib.sha256(raw).hexdigest()}  {path.as_posix()}\n")
    return "".join(rows)


def fingerprint(files):
    return manifest([*files, *SUPPORT])


def digest(rows):
    return hashlib.sha256(rows.encode("utf-8")).hexdigest()


def inherited_digest(files):
    """Check the unmodified core independently of the new comparison statements and proofs."""
    original = set(files) - {Path("Challenge.lean"), PUBLICATION}
    value = digest(manifest(original))
    require(len(original) == 589 and value == INHERITED_SHA256, "Inherited Lean source mismatch")
    return value


def check_manifest():
    """Check a release offline, without building or reading a dependency cache."""
    files = set(release_files())
    lean = {p for p in files if p.suffix == ".lean"}
    require(set(SUPPORT) | RECORDS | lean == files, "Unexpected or missing release file")
    repository = digest(manifest(files, normalize=True))
    summary = [f"Repository: {len(files)} files, {sum(p.stat().st_size for p in files)} bytes",
               f"Lean files: {len(lean)}", f"Verification inputs: {len(files - RECORDS)}"]
    print(*summary, sep="\n")
    hashes = [f"inherited-sha256   {inherited_digest(lean)}",
              f"lean-sha256        {digest(manifest(lean))}",
              f"inputs-sha256      {digest(fingerprint(lean))}",
              f"repository-sha256  {repository}"]
    print(*hashes, sep="\n")
    for path in sorted(RECORDS):
        lines = read(path).splitlines()
        require(all(lines.count(row) == 1 for row in summary + hashes), f"Manifest mismatch in {path}")


def run(logs, job):
    label, args = job
    dest = logs / (label + ".log")
    dest.parent.mkdir(parents=True, exist_ok=True)
    with dest.open("xb") as output:
        p = subprocess.run(["lean", "-j1", "-DautoImplicit=false", "-Dpp.unicode.fun=true", *args],
                           stdout=output, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL)
    return label, p.returncode, dest


def report(result):
    label, status, path = result
    output = read(path)
    print(output, end="", flush=True)
    if label == "Challenge.lean":
        lines = read(label).splitlines()
        expected = [f"{label}:{lines.index(s) + 1}:8: warning: declaration uses `sorry`"
                    for s in STATEMENTS]
        require(status == 0 and output.splitlines() == expected, "Unexpected statement diagnostics")
    else:
        require(status == 0 and "warning:" not in output, f"{label} failed or warned (status {status})")
    return output


def batch(pool, logs, jobs):
    tasks = [pool.submit(run, logs, job) for job in jobs]
    return {job[0]: report(task.result()) for job, task in zip(jobs, tasks)}


def schedule(pool, logs, lib, graph):
    """Keep the longest chains moving. Check logs in a fixed topological order."""
    children = {p: [] for p in graph}
    remaining = {p: len(deps) for p, deps in graph.items()}
    for p, deps in graph.items():
        for d in deps:
            children[d].append(p)
    order = []
    pending = set(graph)
    while pending:
        ready = sorted(p for p in pending if not graph[p].intersection(pending))
        require(ready, "Cycle in project imports")
        order.extend(ready)
        pending.difference_update(ready)
    depth = {}
    for p in reversed(order):
        depth[p] = 1 + max((depth[c] for c in children[p]), default=0)
    print(f"Building {len(order)} modules, longest chain {max(depth.values())}.", flush=True)
    queue = [(-depth[p], p) for p in order if remaining[p] == 0]
    heapq.heapify(queue)
    running = {}
    results = {}
    index = 0
    while running or queue:
        while queue and len(running) < JOBS:
            _, p = heapq.heappop(queue)
            obj = (lib / p).with_suffix(".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            job = (str(p), ["-o", str(obj), str(p)])
            running[pool.submit(run, logs, job)] = p
        finished, _ = wait(running, return_when=FIRST_COMPLETED)
        for task in sorted(finished, key=running.get):
            p = running.pop(task)
            results[p] = task.result()
            if results[p][1] != 0:
                report(results[p])
            for c in children[p]:
                remaining[c] -= 1
                if remaining[c] == 0:
                    heapq.heappush(queue, (-depth[c], c))
        while index < len(order) and order[index] in results:
            p = order[index]
            report(results.pop(p))
            index += 1
            print(f"[{index}/{len(order)}] Built {p}", flush=True)
    require(index == len(order), "Incomplete clean build")


def check_axioms(output, expected):
    found = []
    for line in re.sub(r",\n[ \t]+", ", ", output).splitlines():
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]+)\]", line)
        require(m and sorted(m[2].split(", ")) == sorted(AX), "Unexpected axiom report: " + line)
        found.append(m[1])
    require(found == expected, "Axiom order or coverage mismatch")


def restate():
    code = read("Challenge.lean").removesuffix("end Toth\n")
    for statement in STATEMENTS:
        code = code.replace(statement + "\n", "", 1)
    code = code.replace("public import Mathlib", "public import Mathlib\npublic import Toth.Publication")
    code = code.replace("namespace Toth\n", "namespace Restated\n").replace("end Toth\n", "end Restated\n")
    code += """
theorem thermodynamic (s : ℝ) (hs : 0 < s) : Construction s ∧ Limits s :=
  Toth.thermodynamic s hs

theorem reduction (s : ℝ) (hs : 0 < s) : Absence s ↔ theta s = 0 :=
  Toth.reduction s hs

example : TothConjecture = Toth.TothConjecture := rfl

theorem no_infinite_cycles : TothConjecture := Toth.no_infinite_cycles

theorem all_return (s : ℝ) (hs : 0 < s) :
    ∀ᵐ ω ∂law s, ∀ x : ℤ × ℤ, ∃ n : ℕ, 0 < n ∧ (plane s ω)^[n] x = x := by
  have h : Absence s := no_infinite_cycles s hs
  have e : ∀ᵐ ω ∂law s, ¬∃ x, InfiniteAt (plane s ω) x := by
    rw [ae_iff]
    simpa only [not_not] using h.2.2.2.2.1
  filter_upwards [e] with ω he x
  by_contra z
  exact he ⟨x,fun i hi => z ⟨i+1,Nat.succ_pos _,hi⟩⟩

theorem finite_orbits (s : ℝ) (hs : 0 < s) :
    ∀ᵐ ω ∂law s, ∀ x : ℤ × ℤ,
      (Set.range fun n : ℕ => (plane s ω)^[n] x).Finite := by
  filter_upwards [all_return s hs] with ω ret x
  obtain ⟨n, hn, h⟩ := ret x
  have p : Function.IsPeriodicPt (plane s ω) n x := h
  refine ((Set.finite_Iio n).image (fun j => (plane s ω)^[j] x)).subset ?_
  rintro y ⟨k, rfl⟩
  exact ⟨k % n, Nat.mod_lt k hn, p.iterate_mod_apply k⟩

theorem iterated_tails (s : ℝ) (hs : 0 < s) :
    ∃ F : ℕ → ℝ, (∀ a : ℕ, Tendsto (fun L : ℕ => (law s).real
      {ω | ∀ n : ℕ, 0 < n → n ≤ a → (box s L ω)^[n] (0,0) ≠ (0,0)}) atTop (𝓝 (F a))) ∧
      Tendsto F atTop (𝓝 0) := by
  have h : Absence s := no_infinite_cycles s hs
  refine ⟨planeTail s,?_,h.2.2.2.2.2⟩
  intro a
  refine (h.2.1.1 a).congr' (Eventually.of_forall fun L => ?_)
  unfold torusTail
  apply congrArg (law s).real
  ext ω
  change Long (box s L ω) 0 a ↔ _
  constructor
  · intro k n hn ha
    cases n with
    | zero => omega
    | succ j => exact k j (by omega)
  intro k i hi
  exact k (i+1) (by omega) (by omega)
"""
    restated = ["thermodynamic", "reduction", "no_infinite_cycles", "all_return", "finite_orbits", "iterated_tails"]
    for name, prop, _ in GOALS[1:]:
        short = name.split(".")[1]
        code += f"\nexample : {prop} = Toth.{prop} := rfl\ntheorem {short} : {prop} := {name}\n"
        restated.append(short)
    names = ["Restated." + t for t in restated]
    return (code + "\nend Restated\n\nset_option pp.fullNames true\n" + "".join(
                "#print axioms " + n + "\n" for n in names + TARGETS[1:]),
            names)


def interface_driver():
    """Use the existing Lake traversal with the four exact theorem types in this release."""
    src = read("scripts/Interface.lean")
    start = src.index("  let goal := `Toth.no_infinite_cycles\n")
    end = src.index("  IO.ofExcept (Lake.Check.compareAt challenge solution permitted", start)
    check = """  let goals : Array Name := #[`Toth.no_infinite_cycles, `Toth.ioffe_toth_eq10,
    `Toth.vanishing_long_cycle_mass, `Toth.model_faithfulness]
  let model : Array Name := #[`Toth.TothConjecture, `Toth.IoffeTothEq10,
    `Toth.VanishingLongCycleMass, `Toth.ModelFaithfulness]
  unless names == goals && model.size == names.size do
    throw (IO.userError "Unexpected comparison targets")
  for goal in names, statement in model do
    let some (.thmInfo question) := challenge.constMap[goal]?
      | throw (IO.userError s!"Missing independent statement {goal}")
    unless question.levelParams.isEmpty && question.type == .const statement [] &&
        question.value.consumeMData.isSorry && !question.value.consumeMData.isSyntheticSorry do
      throw (IO.userError s!"Expected just a statement placeholder for {goal}")
    let some (.thmInfo target) := solution.constMap[goal]?
      | throw (IO.userError s!"Missing proof {goal}")
    unless target.levelParams.isEmpty && target.type == .const statement [] do
      throw (IO.userError s!"Unexpected goal or additional parameters for {goal}")
    IO.println s!"Exact theorem type checked for {goal}."
  auditAll "Challenge model" challenge (challengeLocals.filter (fun n => !names.contains n)) permitted
  IO.println s!"{names.size} independent statement placeholders, outside the solution."
"""
    return (src[:start] + check + src[end:]).replace("model and goal match.", "model and goals match.")


def build(work, graph, inventory):
    lib = work / "lib"
    lib.mkdir()
    logs = work / "logs"
    logs.mkdir()
    lean_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], text=True).strip()
    roots = [p for p in lean_path.split(os.pathsep)
             if p and Path(p).resolve() != ROOT / ".lake/build/lib/lean"]
    for root in roots:
        for item in ("Toth", "Solution.olean", "Challenge.olean"):
            require(not (Path(root) / item).exists(), f"Unexpected project artifacts in {root}")
    os.environ["LEAN_PATH"] = os.pathsep.join([str(lib.resolve()), *roots])
    print(f"One build pass, at most {JOBS} workers, one Lean thread each", flush=True)
    with ThreadPoolExecutor(max_workers=JOBS) as pool:
        schedule(pool, logs, lib, graph)
        shadow = work / "Restated.lean"
        source, names = restate()
        shadow.write_text(source, encoding="utf-8")
        reports = batch(pool, logs, [("axioms", ["Axioms.lean"]), ("independent", [str(shadow)])])
        check_axioms(reports["axioms"], inventory)
        check_axioms(reports["independent"], names + TARGETS[1:])
        print(f"Checked {len(inventory) + len(TARGETS) - 1} public and {len(names)} restated theorems.",
              flush=True)
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        ext = "dylib" if sys.platform == "darwin" else "so"
        lake = prefix / "lib" / "lean" / f"libLake_shared.{ext}"
        modules = work / "modules.txt"
        modules.write_text("".join(".".join(p.with_suffix("").parts) + "\n"
                                   for p in sorted(graph) if p != Path("Challenge.lean")), encoding="utf-8")
        driver = work / "ProofInterface.lean"
        driver.write_text(interface_driver(), encoding="utf-8")
        batch(pool, logs, [("interface", [f"--load-dynlib={lake}", "--run",
                                         str(driver), "comparator.json", str(modules)])])


if __name__ == "__main__":
    if sys.argv[1:] == ["--manifest"]:
        check_manifest()
        raise SystemExit(0)
    require(len(sys.argv) == 1, "usage: scripts/check.py [--manifest]")
    start = time.monotonic()
    graph, inventory, files = audit()
    inputs = fingerprint(files)
    print(f"Lean files: {len(files)}. Verification inputs: {len(inputs.splitlines())}.", flush=True)
    print(f"inherited-sha256   {inherited_digest(files)}", flush=True)
    print(f"lean-sha256        {digest(manifest(files))}", flush=True)
    print(f"inputs-sha256      {digest(inputs)}", flush=True)
    work = Path(tempfile.mkdtemp(prefix="verify-", dir=".lake"))
    print("Build directory:", work, flush=True)
    (work / "sources.sha256").write_text(inputs, encoding="utf-8")
    build(work, graph, inventory)
    require(fingerprint(files) == inputs, "Verification inputs changed during build")
    print(f"All local Lean checks passed in {time.monotonic() - start:.1f} seconds.", flush=True)
