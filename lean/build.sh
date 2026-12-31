#!/usr/bin/env bash
set -euo pipefail

# Parameterized stock Lean v4.37.1 module-mode build script for II-16 (no hardcoded user paths).
# Override ELAN_HOME, MATHLIB_PACKAGES, COMPILE_SLOT, MEMGUARD as needed.
ROOT="$(cd "$(dirname "$0")" && pwd)"
BUILD="$ROOT/build"
ELAN_HOME="${ELAN_HOME:-$HOME/.local/share/left-to-solve/elan}"
LEANBIN="$ELAN_HOME/toolchains/leanprover--lean4---v4.37.1/bin"
export PATH="$LEANBIN:$PATH"

run_guarded() {
  if [[ -n "${COMPILE_SLOT:-}" && -x "${COMPILE_SLOT}" && -n "${MEMGUARD:-}" && -x "${MEMGUARD}" ]]; then
    "$COMPILE_SLOT" -- "$MEMGUARD" -- "$@"
  else
    "$@"
  fi
}

mkdir -p "$BUILD"

# Option A (Std-only, zero Mathlib dependency)
run_guarded lean -t0 -j2 -DwarningAsError=true -o "$BUILD/NewFree956.olean" "$ROOT/src/NewFree956.lean"
run_guarded lean -t0 -j2 -DwarningAsError=true -o "$BUILD/NewFree964.olean" "$ROOT/src/NewFree964.lean"

# Option B (shared read-only Mathlib v4.37.1 cache)
if [[ -z "${MATHLIB_PACKAGES:-}" ]]; then
  echo "Set MATHLIB_PACKAGES to a read-only Mathlib v4.37.1 .lake/packages directory to rebuild Periodic/DoubleTest." >&2
  exit 0
fi
MATH_PATH=""
for pkg in "$MATHLIB_PACKAGES"/*; do
  if [[ -d "$pkg/.lake/build/lib/lean" ]]; then
    MATH_PATH="${MATH_PATH:+$MATH_PATH:}$pkg/.lake/build/lib/lean"
  fi
done
export LEAN_PATH="$BUILD:$MATH_PATH"

run_guarded lean -t0 -j2 -DwarningAsError=true -o "$BUILD/Periodic.olean" "$ROOT/src/Periodic.lean"
run_guarded lean -t0 -j2 -DwarningAsError=true -o "$BUILD/DoubleTest.olean" "$ROOT/src/DoubleTest.lean"

LEAN_PATH="$BUILD" lean "$ROOT/AuditNewFree.lean" > "$ROOT/audit_newfree.log"
LEAN_PATH="$BUILD" lean "$ROOT/AuditNewFree964.lean" > "$ROOT/audit_newfree964.log"
LEAN_PATH="$BUILD:$MATH_PATH" lean "$ROOT/AuditPD.lean" > "$ROOT/audit_pd.log"

{
  for mod in NewFree956 Periodic DoubleTest NewFree964; do
    LEAN_PATH="$BUILD:$MATH_PATH" leanchecker -v "$mod"
  done
} > "$ROOT/leanchecker.log" 2>&1

echo "II-16 lean437 build and leanchecker replay complete."
