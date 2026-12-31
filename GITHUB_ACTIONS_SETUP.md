# GitHub Actions Setup for Midnight SHA-256 `BS-C`

## 1. Create a GitHub repository
- Recommended: **Public** repository so free `ubuntu-latest` runners get **4 vCPU / 16 GB RAM** (clears `midnight-sha256-challenge`'s `weakLeanArgs = ["-M12288"]` heap ceiling) and unlimited free CI minutes.
- Standard private runners only have **7 GB RAM**, which can OOM during heavy `CleanMidnight` / `Main` elaboration.

## 2. Add the workflow and `BS-C` files
Push the contents of `bs_c_lean/` to the repo root (or under `bs_c_lean/` — the workflow auto-detects both):
- `BsCCircuit.lean`
- `BsCData.lean`
- `Main.lean`
- `claim.json`
- `.github/workflows/bsc-verify.yml`

## 3. Configure optional `zk.golf` auto-submission
In **Settings -> Secrets and variables -> Actions -> New repository secret**:
- Name: `ZKGOLF_API_KEY`
- Value: your `zk.golf` API Bearer token (never commit it to git).

## 4. Run it
- Every push to `main` touching `bs_c_lean/` or `*.lean` runs:
  1. Banned-token scan (`sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern`, `Lean.ofReduceBool`, `Lean.trustCompiler`).
  2. Cached `elan` + Lean `v4.35.0` + `lake exe cache get` (Mathlib `.olean` cache).
  3. `lake build` on `BsCData`, `BsCCircuit`, and `Main`.
- To submit only after a green build, use **Actions -> BS-C Lean 4.35.0 Verify & Submit -> Run workflow** with `submit = true`. The job checks `in-flight < 3` and uploads repeated flat `artifact` multipart fields (never `.tar.gz`/`.zip`).
- Once all 7 `Challenge.lean` contract theorems (`soundness`, `completeness`, `mainCost`, `admitted`, `rowsHold`, `exportable`, `checked`) are wired, toggle `run_submission_checks = true`.
