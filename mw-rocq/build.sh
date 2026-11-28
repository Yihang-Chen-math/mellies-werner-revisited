#!/usr/bin/env bash
# Build the whole development from scratch and print the axioms of the main results.
# Requires Rocq 9.x with its standard library on PATH (e.g. `opam install rocq-prover`).
set -euo pipefail
cd "$(dirname "$0")"
rm -f ./*.vo ./*.vok ./*.vos ./*.glob ./.*.aux
for f in Syntax Meta Generic ModelF ModelCC ModelECC ModelECCw Sanity Loose Lift Morph Final; do
  echo "== $f.v"
  rocq compile -Q . MW "$f.v"
done
echo "== Assumptions.v"
rocq compile -Q . MW Assumptions.v
