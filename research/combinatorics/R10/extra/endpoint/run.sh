#!/bin/sh
set -eu
cd "$(dirname "$0")"
echo "Config m=4..10, exhaustive grouped incidence masks with DP cross-check, seed=None, outputs groups4.dat..groups10.dat and exact.log"
g++ -std=c++17 -O3 -march=native -DAUDIT exact.cpp -o exact
python3 groups.py
./exact
