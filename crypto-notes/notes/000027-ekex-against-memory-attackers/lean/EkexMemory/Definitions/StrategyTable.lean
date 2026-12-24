import EkexMemory.Definitions.Strategy

/-!
# The strategy of eKEX-402

This is the tree of `code/checks/sets/strategy.txt`, with 847 dialogues. The subtree `t26` has its root at node 26 of that file.
-/

namespace EkexMemory
namespace StrategyTable

/-- A dialogue about `v`. Bob's five probabilities of asking are for no evidence, for one and for several pieces of evidence
against `v`, and for one and for several pieces in its favour. -/
def inner {n : ℕ} (v γ φ nothing onceAgainst oftenAgainst onceFor oftenFor : ℕ) :
    Strategy n → Strategy n → Strategy n → Strategy (n + 1) :=
  .node ⟨v.bodd, .ofNat _ γ, .ofNat _ φ⟩ fun e => .ofNat _ <| match e with
    | .nothing => nothing
    | .once x => if x = v.bodd then onceFor else onceAgainst
    | .often x => if x = v.bodd then oftenFor else oftenAgainst
    | .both => 0

/-- A last dialogue, about `v`. Alice never forces it, and Bob asks unless he has evidence for `v`. The run is discarded if it
comes out open. The bits r₀ and r₁ of the leaf are given as `r` = r₀ + 2r₁. -/
def last (v r : ℕ) : Strategy 1 :=
  inner v 0 0 4096 4096 4096 0 0 (.leaf fun x => (if x then r / 2 else r).bodd) .discard .discard

def t4 : Strategy 4 :=
  inner 0 75 739 2507 4096 4096 0 0
    (inner 1 0 339 4096 4096 4096 0 0
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard)
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard)
    (inner 0 0 1815 1777 4096 4096 816 816
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard)
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard)
    (inner 0 0 0 4096 4096 4096 0 0
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard .discard)
def t26 : Strategy 4 :=
  inner 1 269 1969 1787 4096 4096 0 0
    (inner 1 0 1877 1833 4096 4096 0 0
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard)
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard)
    (inner 1 0 1895 1858 4096 3120 0 0
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard)
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard)
    (inner 0 0 0 2720 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard .discard)
def t54 : Strategy 4 :=
  inner 0 153 1845 1727 4096 4096 80 80
    (inner 0 0 1764 1736 4096 4096 1232 1232
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard)
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard)
    (inner 0 0 1744 1727 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard)
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard)
    (inner 0 0 0 1149 4096 4096 80 80
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard .discard)
def t3 : Strategy 5 := inner 1 232 725 1697 4096 4096 0 0 t4 t26 t54
def t77 : Strategy 4 :=
  inner 0 142 1292 2447 4096 4096 0 0
    (inner 1 0 342 4096 4096 3792 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 0) .discard .discard)
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard)
    (inner 0 0 1833 1808 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard)
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard)
    (inner 1 0 1959 1834 4096 4096 709 816
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard)
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard)
def t102 : Strategy 4 :=
  inner 0 531 1640 1916 3776 3776 0 0
    (inner 0 0 0 0 4096 4096 656 656
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard .discard)
    (inner 1 0 0 1654 4096 4096 0 0
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard .discard)
    (inner 0 0 0 672 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard .discard)
def t124 : Strategy 4 :=
  inner 0 166 1879 1777 4096 4096 80 80
    (inner 0 0 1789 1772 4096 4096 1232 1232
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard)
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard)
    (inner 0 0 1780 1770 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard)
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard)
    (inner 0 0 0 1400 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard .discard)
def t76 : Strategy 5 := inner 1 413 746 2174 3776 3776 0 0 t77 t102 t124
def t147 : Strategy 4 :=
  inner 1 238 1216 2156 4096 3952 0 0
    (inner 0 0 642 4096 4096 4096 0 0
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard)
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard)
    (inner 1 0 1954 1897 4096 3776 816 816
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard)
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard)
    (inner 0 0 1944 1811 4096 4096 0 80
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard)
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard)
def t175 : Strategy 4 :=
  inner 1 548 1678 2046 4096 4096 0 0
    (inner 1 0 0 0 4096 4096 656 656
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 0) .discard .discard) .discard .discard)
    (inner 1 0 0 2533 4096 4096 0 0
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard .discard)
    (inner 1 0 0 745 4096 4096 0 0
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard .discard)
def t197 : Strategy 4 :=
  inner 1 391 2032 1806 4096 4096 0 0
    (inner 1 0 1936 1886 4096 4096 1232 1232
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard)
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard)
    (inner 1 0 1959 1915 4096 4096 816 816
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard)
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard)
    (inner 0 0 0 2443 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard .discard)
def t146 : Strategy 5 := inner 0 776 1297 2268 4096 4096 0 0 t147 t175 t197
def t2 : Strategy 6 := inner 0 588 1413 1684 4096 4096 0 0 t3 t76 t146
def t221 : Strategy 4 :=
  inner 0 276 1911 1527 4096 3749 816 816
    (inner 0 0 0 0 4096 3641 816 816
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard .discard)
    (inner 0 0 0 0 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard .discard)
    (inner 0 0 1716 768 4096 4096 816 816
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard)
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard)
def t246 : Strategy 4 :=
  inner 0 259 1957 1646 4096 4096 0 0
    (inner 0 0 0 0 4096 3623 816 816
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard .discard)
    (inner 0 0 0 0 4096 4096 816 816
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard .discard)
    (inner 0 0 0 717 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard .discard)
def t274 : Strategy 4 :=
  inner 0 0 1956 1213 3758 3772 0 0
    (inner 0 0 0 0 4096 4096 656 656
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard .discard)
    (inner 1 0 0 2829 4096 4096 0 0
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard .discard)
    .discard
def t220 : Strategy 5 := inner 0 550 2000 1326 4096 4096 0 0 t221 t246 t274
def t297 : Strategy 4 :=
  inner 1 0 2170 1929 4096 4096 0 0
    (inner 1 0 0 0 4096 4096 0 64
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 0) .discard .discard) .discard .discard)
    (inner 1 0 1977 1818 4096 4096 816 816
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard)
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard)
    .discard
def t322 : Strategy 4 :=
  inner 0 523 1623 1863 3776 3776 0 0
    (inner 0 0 0 0 4096 4096 656 656
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard .discard)
    (inner 0 0 0 2406 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard .discard)
    (inner 0 0 0 644 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard .discard)
def t344 : Strategy 4 :=
  inner 1 0 1977 1776 4096 4096 0 0
    (inner 1 0 0 0 4096 4096 0 0
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 0) .discard .discard) .discard .discard)
    (inner 1 0 0 1819 4096 4096 0 0
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard .discard)
    .discard
def t296 : Strategy 5 := inner 1 915 2031 2098 2752 2752 0 0 t297 t322 t344
def t370 : Strategy 4 :=
  inner 0 331 1980 1283 3904 3968 160 160
    (inner 0 0 0 0 4096 4096 816 816
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard .discard)
    (inner 0 0 0 0 4096 4096 160 160
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard .discard)
    (inner 0 0 1761 491 4096 4096 816 816
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard)
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard)
def t392 : Strategy 4 :=
  inner 1 541 1584 2535 4096 4096 816 816
    (inner 1 0 2017 1799 4096 4096 1232 1232
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard)
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard)
    (inner 0 0 0 946 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard .discard)
    (inner 1 0 0 1274 4096 4096 0 0
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard .discard)
def t414 : Strategy 4 :=
  inner 0 0 1941 980 3360 3360 0 0
    (inner 0 0 0 0 4096 4096 656 656
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard .discard)
    (inner 0 0 0 1038 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard .discard)
    .discard
def t369 : Strategy 5 := inner 0 873 1962 1112 4096 4096 0 0 t370 t392 t414
def t219 : Strategy 6 := inner 0 1307 2056 1221 4096 4096 0 0 t220 t296 t369
def t438 : Strategy 4 :=
  inner 1 118 789 2566 4096 4096 0 160
    (inner 0 0 517 4096 4096 4096 0 0
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard)
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard)
    (inner 1 0 1925 1828 4096 4096 0 0
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard)
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard)
    (inner 0 0 1836 1811 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard)
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard)
def t466 : Strategy 4 :=
  inner 0 258 718 2968 4080 4080 0 0
    (inner 0 0 688 4096 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 0) .discard .discard)
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard)
    (inner 1 0 0 1272 4096 4096 0 0
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard .discard)
    (inner 1 0 1888 1847 4096 4096 0 0
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard)
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard)
def t488 : Strategy 4 :=
  inner 1 205 548 2821 3968 3968 0 0
    (inner 1 0 492 4096 4096 4080 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 0) .discard .discard)
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard)
    (inner 0 0 0 1456 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard .discard)
    (inner 0 0 1849 1831 4096 3072 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard)
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard)
def t437 : Strategy 5 := inner 1 397 996 1783 4096 4096 0 0 t438 t466 t488
def t517 : Strategy 4 :=
  inner 0 327 1988 1513 4096 4096 816 816
    (inner 0 0 0 0 4096 3327 816 816
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard .discard)
    (inner 0 0 0 0 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard .discard)
    (inner 0 0 0 560 4096 4096 656 656
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard .discard)
def t542 : Strategy 4 :=
  inner 1 536 1449 1952 3776 3776 0 0
    (inner 1 0 1125 967 4096 4096 656 656
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard)
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard)
    (inner 0 0 0 1268 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard .discard)
    (inner 1 0 0 943 4096 4096 0 0
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard .discard)
def t564 : Strategy 4 :=
  inner 0 0 1966 1435 3744 3744 0 0
    (inner 0 0 0 0 4096 4096 656 656
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard .discard)
    (inner 0 0 0 1485 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard .discard)
    .discard
def t516 : Strategy 5 := inner 0 908 2025 1709 4096 4096 0 0 t517 t542 t564
def t587 : Strategy 4 :=
  inner 1 207 761 2300 4096 4096 0 0
    (inner 1 0 515 4096 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 0) .discard .discard)
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard)
    (inner 1 0 1994 1809 4096 4096 816 816
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard)
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard)
    (inner 0 0 1882 1855 4096 4096 816 816
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard)
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard)
def t612 : Strategy 4 :=
  inner 0 512 1397 1724 4096 4096 816 816
    (inner 0 0 1106 921 4096 4096 1232 1232
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard)
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard)
    (inner 1 0 0 1398 4096 4096 0 0
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard .discard)
    (inner 0 0 0 812 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard .discard)
def t634 : Strategy 4 :=
  inner 1 216 539 2723 4096 4096 0 0
    (inner 1 0 472 4096 4096 4080 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 0) .discard .discard)
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard)
    (inner 0 0 0 1580 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard .discard)
    (inner 0 0 1869 1854 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard)
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard)
def t586 : Strategy 5 := inner 1 579 983 2120 4096 4096 0 0 t587 t612 t634
def t436 : Strategy 6 := inner 1 913 1348 1818 4096 4096 0 0 t437 t516 t586
def t1 : Strategy 7 := inner 1 1260 1719 1773 3280 3280 0 208 t2 t219 t436
def t662 : Strategy 4 :=
  inner 0 0 0 3643 4096 4096 0 0
    (inner 1 0 0 0 4096 4096 0 0
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 0) .discard .discard) .discard .discard)
    .discard
    .discard
def t673 : Strategy 4 :=
  inner 1 0 0 0 4096 3030 528 528
    (inner 0 0 0 2217 4096 4096 0 0
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 0) .discard .discard) .discard .discard)
    .discard
    .discard
def t698 : Strategy 4 :=
  inner 1 0 1940 1213 4096 4096 816 816
    (inner 1 0 0 0 4096 4096 656 656
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 0) .discard .discard) .discard .discard)
    (inner 1 0 0 0 4096 4096 0 0
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 0) .discard .discard) .discard .discard)
    .discard
def t661 : Strategy 5 := inner 1 433 1919 1512 4047 3334 816 816 t662 t673 t698
def t714 : Strategy 4 :=
  inner 1 122 1790 1617 4096 4096 816 816
    (inner 1 0 0 0 4096 4096 1232 1232
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 0) .discard .discard) .discard .discard)
    (inner 0 0 0 4096 4096 4096 0 0
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard .discard)
    (inner 0 0 0 3509 4096 4096 656 656
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard .discard)
def t736 : Strategy 4 :=
  inner 1 0 1766 1664 4096 4096 160 160
    (inner 1 0 0 0 4096 4096 1232 1232
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 0) .discard .discard) .discard .discard)
    (inner 1 0 0 0 4096 3776 816 816
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard .discard)
    .discard
def t761 : Strategy 4 :=
  inner 1 0 1965 1403 4096 3904 0 0
    (inner 1 0 0 0 4096 4096 656 656
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 0) .discard .discard) .discard .discard)
    (inner 0 0 0 2642 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard .discard)
    .discard
def t713 : Strategy 5 := inner 1 333 1821 1439 4096 4096 816 816 t714 t736 t761
def t784 : Strategy 4 :=
  inner 1 0 1776 1235 4096 4096 1232 1232
    (inner 1 0 0 0 4096 4096 816 816
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 0) .discard .discard) .discard .discard)
    (inner 1 0 0 0 4096 4096 816 816
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 0) .discard .discard) .discard .discard)
    .discard
def t806 : Strategy 4 :=
  inner 1 498 1370 1613 4096 4096 0 0
    (inner 1 0 1090 893 4096 4096 1232 1232
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard)
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard)
    (inner 1 0 0 2633 4096 4096 0 0
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard .discard)
    (inner 0 0 0 3345 4096 3744 160 160
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard .discard)
def t783 : Strategy 5 := inner 1 0 1891 1102 4096 4096 816 816 t784 t806 .discard
def t660 : Strategy 6 := inner 1 791 2441 1758 4096 3520 656 656 t661 t713 t783
def t852 : Strategy 4 :=
  inner 0 228 1934 1698 4096 4096 816 816
    (inner 0 0 1846 1769 4096 4096 816 816
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard)
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard)
    (inner 0 0 1862 1797 4096 4096 656 656
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard)
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard)
    (inner 0 0 0 909 4096 4096 160 160
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard .discard)
def t880 : Strategy 4 :=
  inner 0 311 1991 1753 4096 4096 320 320
    (inner 0 0 1897 1830 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard)
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard)
    (inner 0 0 1920 1861 4096 3808 816 816
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard)
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard)
    (inner 0 0 0 1238 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard .discard)
def t905 : Strategy 4 :=
  inner 0 483 1536 1621 3744 3744 816 816
    (inner 0 0 0 0 4096 4096 656 656
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard .discard)
    (inner 1 0 0 1855 4096 4096 0 0
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard .discard)
    (inner 0 0 0 523 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard .discard)
def t851 : Strategy 5 := inner 0 671 2071 1537 4096 4096 816 816 t852 t880 t905
def t928 : Strategy 4 :=
  inner 1 301 1972 1472 4096 4096 816 816
    (inner 1 0 0 0 4096 3263 816 816
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 0) .discard .discard) .discard .discard)
    (inner 1 0 0 0 4096 4096 0 0
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 0) .discard .discard) .discard .discard)
    (inner 0 0 0 3618 4096 3776 816 816
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard .discard)
def t953 : Strategy 4 :=
  inner 0 541 1588 2159 4096 4096 816 816
    (inner 0 0 2039 1737 4096 4096 1232 1232
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard)
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard)
    (inner 0 0 0 2886 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard .discard)
    (inner 0 0 0 999 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard .discard)
def t975 : Strategy 4 :=
  inner 1 0 1961 1320 4096 4096 816 816
    (inner 1 0 0 0 4096 4096 656 656
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 0) .discard .discard) .discard .discard)
    (inner 1 0 0 1373 4096 4096 0 0
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard .discard)
    .discard
def t927 : Strategy 5 := inner 1 939 2087 1583 4096 4096 0 0 t928 t953 t975
def t998 : Strategy 4 :=
  inner 0 357 2095 1676 4096 4096 1232 1232
    (inner 0 0 0 0 4096 4096 816 816
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard .discard)
    (inner 0 0 1989 1771 4096 4096 816 816
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard)
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard)
    (inner 0 0 0 577 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard .discard)
def t1020 : Strategy 4 :=
  inner 1 528 1431 1869 4096 4096 816 816
    (inner 1 0 1120 952 4096 4096 1232 1232
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard)
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard)
    (inner 0 0 0 1314 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard .discard)
    (inner 0 0 0 3201 4096 4096 816 816
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard .discard)
def t1042 : Strategy 4 :=
  inner 0 592 2074 1423 3360 3360 0 0
    (inner 0 0 0 0 4096 4096 656 656
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard .discard)
    (inner 0 0 0 1524 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard .discard)
    (inner 0 0 0 330 4096 4096 656 656
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard .discard)
def t997 : Strategy 5 := inner 0 931 1963 1615 4096 4096 0 0 t998 t1020 t1042
def t850 : Strategy 6 := inner 0 1429 2222 1875 2768 2768 656 656 t851 t927 t997
def t1066 : Strategy 4 :=
  inner 1 0 1659 1373 4096 4096 144 144
    (inner 1 0 0 0 4096 4096 816 816
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 0) .discard .discard) .discard .discard)
    (inner 1 0 0 0 4096 4096 656 656
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 0) .discard .discard) .discard .discard)
    .discard
def t1088 : Strategy 4 :=
  inner 1 0 1810 1565 4096 4080 800 800
    (inner 1 0 0 0 4096 4096 816 816
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 0) .discard .discard) .discard .discard)
    (inner 1 0 0 0 4096 4096 816 816
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 0) .discard .discard) .discard .discard)
    .discard
def t1065 : Strategy 5 := inner 1 0 1725 1154 4096 4096 80 80 t1066 t1088 .discard
def t1133 : Strategy 4 :=
  inner 0 491 2068 1674 4096 4096 816 816
    (inner 0 0 1957 1834 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard)
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard)
    (inner 0 0 1985 1872 4096 4016 816 816
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard)
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard)
    (inner 0 0 0 1205 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard .discard)
def t1158 : Strategy 4 :=
  inner 1 0 1973 1638 2624 2624 416 416
    (inner 1 0 0 0 4096 4096 656 656
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 0) .discard .discard) .discard .discard)
    (inner 1 0 0 1684 4096 4096 0 0
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard .discard)
    .discard
def t1180 : Strategy 4 :=
  inner 0 515 1404 1754 2944 2944 0 0
    (inner 0 0 1109 928 4096 4096 656 656
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard)
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard)
    (inner 0 0 0 2716 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard .discard)
    (inner 1 0 0 3267 4096 1952 1072 1072
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard .discard)
def t1132 : Strategy 5 := inner 0 955 1786 2296 4096 4096 0 0 t1133 t1158 t1180
def t1203 : Strategy 4 :=
  inner 1 0 1799 1121 4096 3968 160 160
    (inner 1 0 0 0 4096 4096 816 816
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 0) .discard .discard) .discard .discard)
    (inner 1 0 0 0 4096 4096 160 160
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 0) .discard .discard) .discard .discard)
    .discard
def t1225 : Strategy 4 :=
  inner 1 0 1981 1962 4096 4096 816 816
    (inner 1 0 0 0 4096 4096 1232 1232
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 0) .discard .discard) .discard .discard)
    (inner 1 0 0 2001 4096 4096 0 0
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard .discard)
    .discard
def t1247 : Strategy 4 :=
  inner 1 0 1916 726 1264 1264 816 816
    (inner 1 0 0 0 4096 4096 0 0
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 0) .discard .discard) .discard .discard)
    (inner 0 0 0 3307 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard .discard)
    .discard
def t1202 : Strategy 5 := inner 1 968 2120 796 3360 3360 0 0 t1203 t1225 t1247
def t1064 : Strategy 6 := inner 1 1298 2195 1046 4096 4096 0 0 t1065 t1132 t1202
def t659 : Strategy 7 := inner 1 1713 2477 1273 4096 4096 0 0 t660 t850 t1064
def t1272 : Strategy 4 :=
  inner 0 0 1154 4096 4096 4096 0 0
    (inner 0 0 0 2793 4096 4096 0 128
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard .discard)
    (inner 0 0 0 0 4096 3777 366 816
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard .discard)
    .discard
def t1303 : Strategy 4 :=
  inner 0 241 2114 1927 4096 4096 784 784
    (inner 0 0 0 0 4096 4096 1232 1232
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard .discard)
    (inner 0 0 1873 1798 4096 3808 816 816
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard)
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard)
    (inner 0 0 0 878 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard .discard)
def t1328 : Strategy 4 :=
  inner 0 342 735 2596 4096 4096 0 0
    (inner 0 0 640 4096 4096 4080 0 0
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard)
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard)
    (inner 1 0 0 1743 4096 4096 0 0
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard .discard)
    (inner 1 0 1957 1927 4096 4096 0 0
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard)
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard)
def t1271 : Strategy 5 := inner 0 416 1522 2459 4096 4096 0 0 t1272 t1303 t1328
def t1354 : Strategy 4 :=
  inner 0 0 1874 1445 4096 4096 1232 1232
    (inner 0 0 0 0 4096 4096 816 816
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard .discard)
    (inner 0 0 0 0 4096 4096 816 816
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard .discard)
    .discard
def t1376 : Strategy 4 :=
  inner 0 753 2337 1708 4096 4096 0 0
    (inner 0 0 0 0 4096 4096 816 816
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard .discard)
    (inner 0 0 2048 1758 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard)
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard)
    (inner 0 0 0 857 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard .discard)
def t1398 : Strategy 4 :=
  inner 0 0 1954 1175 3440 3440 0 0
    (inner 0 0 0 0 4096 4096 656 656
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard .discard)
    (inner 0 0 0 1230 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard .discard)
    .discard
def t1353 : Strategy 5 := inner 0 1028 2296 1176 4096 4096 416 416 t1354 t1376 t1398
def t1421 : Strategy 4 :=
  inner 0 0 1783 1676 4096 4096 816 816
    (inner 0 0 0 0 4096 4096 816 816
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard .discard)
    (inner 0 0 0 0 4096 3010 656 656
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard .discard)
    .discard
def t1449 : Strategy 4 :=
  inner 0 218 2121 1976 4096 4096 0 0
    (inner 0 0 0 0 4096 4096 1232 1232
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard .discard)
    (inner 0 0 1843 1793 4096 3440 656 656
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard)
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard)
    (inner 0 0 0 1008 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard .discard)
def t1474 : Strategy 4 :=
  inner 0 0 1974 1661 2624 2624 416 416
    (inner 0 0 0 0 4096 4096 656 656
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard .discard)
    (inner 1 0 0 2390 4096 4096 0 0
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard .discard)
    .discard
def t1420 : Strategy 5 := inner 0 446 2141 1790 4096 4096 224 224 t1421 t1449 t1474
def t1270 : Strategy 6 := inner 1 1112 1679 2246 4096 4096 513 464 t1271 t1353 t1420
def t1498 : Strategy 4 :=
  inner 1 247 1933 1649 4096 3799 816 816
    (inner 1 0 0 0 4096 2243 816 816
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 0) .discard .discard) .discard .discard)
    (inner 1 0 0 0 4096 3683 816 816
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 0) .discard .discard) .discard .discard)
    (inner 1 0 1767 931 4096 4096 816 816
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard)
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 0) .discard .discard) .discard)
def t1526 : Strategy 4 :=
  inner 1 303 1990 1699 4096 4096 816 816
    (inner 1 0 1894 1799 4096 4096 1232 1232
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard)
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard)
    (inner 1 0 1919 1835 4096 3808 816 816
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard)
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard)
    (inner 0 0 0 3107 4096 3440 816 816
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard .discard)
def t1551 : Strategy 4 :=
  inner 1 0 1970 1547 4015 3776 816 816
    (inner 1 0 0 0 4096 4096 656 656
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 0) .discard .discard) .discard .discard)
    (inner 1 0 0 1595 4096 4096 0 0
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard .discard)
    .discard
def t1497 : Strategy 5 := inner 1 603 2194 1683 4096 4096 656 656 t1498 t1526 t1551
def t1574 : Strategy 4 :=
  inner 0 323 1988 1544 4096 4096 816 816
    (inner 0 0 0 0 4096 3502 816 816
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard .discard)
    (inner 0 0 0 0 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard .discard)
    (inner 0 0 0 603 4096 4096 656 656
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard .discard)
def t1599 : Strategy 4 :=
  inner 1 535 1596 1983 4096 4096 816 816
    (inner 1 0 2054 1707 4096 4096 1232 1232
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard)
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard)
    (inner 0 0 0 1348 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard .discard)
    (inner 1 0 0 879 4096 4096 0 0
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard .discard)
def t1621 : Strategy 4 :=
  inner 0 0 1968 1488 3776 3776 0 0
    (inner 0 0 0 0 4096 4096 656 656
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard .discard)
    (inner 0 0 0 1537 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard .discard)
    .discard
def t1573 : Strategy 5 := inner 0 966 2149 1825 2864 2864 0 0 t1574 t1599 t1621
def t1644 : Strategy 4 :=
  inner 1 0 1894 1460 4096 4096 1232 1232
    (inner 1 0 0 0 4096 4096 816 816
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 0) .discard .discard) .discard .discard)
    (inner 1 0 0 0 4096 4096 816 816
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 0) .discard .discard) .discard .discard)
    .discard
def t1666 : Strategy 4 :=
  inner 0 542 1585 2266 3776 3776 0 0
    (inner 0 0 2031 1756 4096 4096 1232 1232
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard)
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard)
    (inner 0 0 0 2965 4096 3440 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard .discard)
    (inner 0 0 0 1075 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard .discard)
def t1688 : Strategy 4 :=
  inner 1 0 1958 1245 3120 3120 0 0
    (inner 1 0 0 0 4096 4096 656 656
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 0) .discard .discard) .discard .discard)
    (inner 0 0 0 2798 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard .discard)
    .discard
def t1643 : Strategy 5 := inner 1 947 2106 1538 3440 3440 816 816 t1644 t1666 t1688
def t1496 : Strategy 6 := inner 1 1337 2143 1640 3440 3440 816 816 t1497 t1573 t1643
def t1712 : Strategy 4 :=
  inner 0 277 1892 1487 4096 3748 816 816
    (inner 0 0 0 0 4096 3438 816 816
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard .discard)
    (inner 0 0 0 0 4096 2886 816 816
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard .discard)
    (inner 0 0 1690 723 4096 4096 816 816
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard)
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard)
def t1740 : Strategy 4 :=
  inner 0 0 1869 1630 4096 4096 1232 1232
    (inner 0 0 0 0 4096 4096 816 816
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard .discard)
    (inner 0 0 0 0 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard .discard)
    .discard
def t1765 : Strategy 4 :=
  inner 0 0 1951 1117 3120 3120 0 0
    (inner 0 0 0 0 4096 4096 656 656
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard .discard)
    (inner 1 0 0 2923 4096 4096 0 0
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard .discard)
    .discard
def t1711 : Strategy 5 := inner 0 507 1917 1221 4096 4096 0 0 t1712 t1740 t1765
def t1788 : Strategy 4 :=
  inner 1 501 2283 1893 4096 4096 816 816
    (inner 1 0 0 0 4096 4096 0 0
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 0) .discard .discard) .discard .discard)
    (inner 1 0 1995 1826 4096 4096 0 0
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard)
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard)
    (inner 1 0 0 936 4096 4096 0 0
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard .discard)
def t1810 : Strategy 4 :=
  inner 0 0 1979 1855 2608 2608 416 416
    (inner 0 0 0 0 4096 4096 656 656
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard .discard)
    (inner 0 0 0 1896 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard .discard)
    .discard
def t1832 : Strategy 4 :=
  inner 1 506 1586 1753 3120 3120 0 0
    (inner 1 0 0 0 4096 4096 656 656
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 0) .discard .discard) .discard .discard)
    (inner 0 0 0 1765 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard .discard)
    (inner 1 0 0 587 4096 4096 0 0
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard .discard)
def t1787 : Strategy 5 := inner 1 896 1717 2022 4016 4016 0 0 t1788 t1810 t1832
def t1855 : Strategy 4 :=
  inner 0 335 1969 1226 3904 3952 160 160
    (inner 0 0 0 0 4096 4096 816 816
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard .discard)
    (inner 0 0 0 0 4096 4096 160 160
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard .discard)
    (inner 0 0 1741 450 4096 4096 816 816
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard)
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard)
def t1877 : Strategy 4 :=
  inner 0 546 1672 2025 4096 4096 816 816
    (inner 0 0 0 0 4096 4096 1232 1232
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard .discard)
    (inner 1 0 0 1577 4096 4096 0 0
      (inner 0 0 0 4096 4096 4096 0 0 (last 0 1) .discard .discard) .discard .discard)
    (inner 0 0 0 733 4096 4096 0 0
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard .discard)
def t1899 : Strategy 4 :=
  inner 0 0 1934 896 2784 2784 576 576
    (inner 0 0 0 0 4096 4096 656 656
      (inner 1 0 0 4096 4096 4096 0 0 (last 1 0) .discard .discard) .discard .discard)
    (inner 1 0 0 3140 4096 4096 0 0
      (inner 0 0 0 4096 4096 4096 0 0 (last 1 2) .discard .discard) .discard .discard)
    .discard
def t1854 : Strategy 5 := inner 0 886 1974 986 2464 2464 0 0 t1855 t1877 t1899
def t1710 : Strategy 6 := inner 0 1321 2121 1154 4096 4096 0 0 t1711 t1787 t1854
def t1269 : Strategy 7 := inner 0 1717 2482 1563 3872 3872 0 0 t1270 t1496 t1710

end StrategyTable

open StrategyTable in
/-- The strategy of eKEX-402. -/
def strategy : Strategy 8 := StrategyTable.inner 0 1876 2469 1494 2784 2784 656 656 t1 t659 t1269

end EkexMemory
