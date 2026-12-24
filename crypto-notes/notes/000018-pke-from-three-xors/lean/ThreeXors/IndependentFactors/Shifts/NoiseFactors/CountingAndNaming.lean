import ThreeXors.IndependentFactors.Shifts.NoiseFactors.CodesForGadgets
import ThreeXors.IndependentFactors.Shifts.NoiseFactors.CountingTermsAndPosts
import ThreeXors.IndependentFactors.Shifts.NoiseFactors.GadgetsFromPads

/-! # There are enough names

Lemma 25.20(c) and (d), with other exponents. For a noise design with factor data, the numbers of programs, sites,
names, boxes and unknown terms are powers of the number of chunks. So there is an edge numbering (`exists_numbered`)
and, with enough regions, a factor naming (`exists_names`), and the loss of the hybrids is such a power too
(`count_le`). -/

noncomputable section

namespace Pke.IndependentFactors.Lane

open Pke.Keys Noise Classical

variable {Nd : Type} {C : Codes} {X : Type} [Fintype Nd] [Fintype X] [DecidableEq X] {w : World Nd C X} {N : Sys w}

namespace Data

/-- The hypothesis of Lemma 25.20: the basic index sets, and the bound `depth` on the stacks of a program, have exponent
`a`. The base is the number of chunks. -/
structure Few (D : Data N) (a : ℕ) : Prop where
  roots : CardLe (Fintype.card C.Chunk) D.Root a
  inputs : CardLe (Fintype.card C.Chunk) D.V a
  edges : CardLe (Fintype.card C.Chunk) (Option D.W.Ed) a
  nodes : CardLe (Fintype.card C.Chunk) (Nd × D.J) a
  depth : (2 * D.Sz + 2) ^ (D.L + 2) ≤ Fintype.card C.Chunk ^ a
  lanes : CardLe (Fintype.card C.Chunk) N.chart.Lane a
  legs : CardLe (Fintype.card C.Chunk) (Legs N) a
  conts : CardLe (Fintype.card C.Chunk) (Conts N) a
  tags : ∀ l, CardLe (Fintype.card C.Chunk) {t // N.IsFactorTag l t} a

/-- The lengths in a factor naming are no larger than necessary: words of length `4 * a` for the sharing, and few bit
strings. -/
structure Names.Short {D : Data N} {S : Keys.Sub X} {lam : ℕ} (ν : D.Names S lam) (a : ℕ) : Prop where
  l : ν.l = 4 * a
  m : 3 ^ ν.m ≤ Fintype.card C.Chunk ^ (182 * a)

omit [Fintype Nd] in
/-- The programs do not depend on the edge numbering. -/
theorem heads_update (D : Data N) (pa ρ) : heads { D with pa := pa } ρ = D.heads ρ := by
  cases ρ <;> rfl

namespace Few
variable {D : Data N} {a : ℕ}

/-- For a small configuration the index sets of the noise design are few, so only those of the factor data need a
bound. -/
theorem of_small {k u r c : ℕ} (small : w.Small N.L₀ k u) (nLeg : N.nLeg ≤ (2 ^ u) ^ c)
    (base : 2 ^ u ≤ Fintype.card C.Chunk ^ r) (ha : r * (13 * w.Q k + c) ≤ a)
    (roots : CardLe (Fintype.card C.Chunk) D.Root a) (inputs : CardLe (Fintype.card C.Chunk) D.V a)
    (edges : CardLe (Fintype.card C.Chunk) (Option D.W.Ed) a) (nodes : CardLe (Fintype.card C.Chunk) (Nd × D.J) a)
    (depth : (2 * D.Sz + 2) ^ (D.L + 2) ≤ Fintype.card C.Chunk ^ a) : D.Few a :=
  have : 60 ≤ w.Q k := le_expQ ..
  have key {α : Type} {e : ℕ} (hα : CardLe (2 ^ u) α e) (he : e ≤ 13 * w.Q k + c) :
      CardLe (Fintype.card C.Chunk) α a := ((hα.mono he).of_le_pow roots.two_le base).mono ha
  ⟨roots, inputs, edges, nodes, depth, key small.lanes (by omega), key (small.legs nLeg) (by omega),
    key (small.factorContents nLeg) le_rfl,
    fun _ => key ((small.helperTags N.me).of_imp fun _ ht => ⟨_, _, ht⟩) (by omega)⟩

variable (h : D.Few a)
include h

section
omit [Fintype Nd]

theorem two_le : 2 ≤ Fintype.card C.Chunk := h.roots.two_le

theorem pos : 0 < a := Nat.pos_of_ne_zero fun e => by
  have := h.depth
  rw [e, pow_zero] at this
  exact this.not_gt (Nat.one_lt_pow (by omega) (by omega))

end

/-- The number of node pairs. -/
theorem cores : CardLe (Fintype.card C.Chunk) (Cores w D.J) (2 * a) :=
  ((h.nodes.padNodes w.σ.mid 0).prod (h.nodes.padNodes w.σ.mid 0)).mono

/-- The number of programs. -/
theorem programs : CardLe (Fintype.card C.Chunk) D.Rt (6 * a) :=
  (h.roots.sum ((h.conts.prod h.inputs).prod (h.cores.prod (.bool h.two_le)))).mono (by have := h.pos; omega)

omit [Fintype Nd] in
/-- The number of stacks of a program. -/
theorem vertices (ρ : D.Rt) : CardLe (Fintype.card C.Chunk) {x // (D.heads ρ).IsVertex D.below x} a :=
  ⟨h.two_le, Head.finite_isVertex, Head.ncard_isVertex_le.trans h.depth⟩

/-- The number of sites. -/
theorem sites : CardLe (Fintype.card C.Chunk) D.Site (9 * a) :=
  (((h.programs.sigma h.vertices).prod (h.conts.sigma fun c => h.tags c.1.lane)).of_range
    (fun x => Spot.mk x.1.1 x.1.2 x.2.1 x.2.2) fun σ hσ => ⟨(⟨σ.ρ, σ.x, hσ.vertex⟩, ⟨σ.c, σ.t, hσ.tag⟩), rfl⟩).mono

/-- All basic index sets of `Geo` have the exponent of the sites. -/
theorem geo (S : Keys.Sub X) : (D.geo S).Few (Fintype.card C.Chunk) (9 * a) :=
  ⟨by have := h.pos; omega, h.lanes.mono, h.inputs.mono, h.legs.mono, h.conts.mono, h.sites, h.edges.mono,
    h.roots.mono, h.cores.mono⟩

variable (S : Keys.Sub X)

/-- The number of names. -/
theorem names : CardLe (Fintype.card C.Chunk) (D.geo S).Name (27 * a) := (h.geo S).names.mono

/-- The number of boxes. -/
theorem cells : CardLe (Fintype.card C.Chunk) (D.geo S).Cell (63 * a) := (h.geo S).cells.mono

/-- The number of unknown terms. -/
theorem debts : CardLe (Fintype.card C.Chunk) (D.geo S).Debt (90 * a) := (h.geo S).debts.mono

/-- Lemma 25.20(c): if the design has enough helper names of the edge mode, then there is an edge numbering. -/
theorem exists_numbered (hn : Fintype.card C.Chunk ^ (8 * a) ≤ N.nH true) : ∃ pa, Numbered { D with pa := pa } := by
  have edges : CardLe _ {x : D.Rt × Option (List D.W.Wire) × Option D.W.Ed // (D.heads x.1).IsVertex D.below x.2.1}
      (8 * a) :=
    (((h.programs.sigma h.vertices).prod h.edges).of_range (fun x => (x.1.1, x.1.2.1, x.2))
      fun x hx => ⟨(⟨x.1, x.2.1, hx⟩, x.2.2), rfl⟩).mono
  obtain ⟨pa, inj, lt⟩ := edges.exists_injOn_lt hn
  exact ⟨pa, by simpa only [heads_update] using inj, fun x _ => lt x⟩

variable {τ : Tools w.σ} {m : ℕ} (hm : ∀ s, (τ.fall s).m ≤ m)
include hm

/-- A form of Lemma 25.20(d): with enough regions there is a factor naming. -/
theorem exists_names (hK : areas a τ.b m ≤ Fintype.card C.Area) : ∃ ν : D.Names S τ.lam, ν.Good ∧ ν.Short a := by
  have two := h.two_le
  have := h.pos
  have := le_areas a τ.b m
  obtain ⟨m', bits, hbits, words, ⟨home⟩, ⟨node⟩, ⟨name⟩, ⟨debt⟩⟩ := (h.geo S).exists_words h.nodes.mono (by omega)
  have full := h.nodes.padNodes (σ := w.σ) w.σ.last τ.lam
  obtain ⟨comp⟩ := Naming.nonempty_of_card_le
    (((h.conts.prod h.inputs).prod (full.prod full)).mono (b := 4 * a)).card_le
  refine ⟨⟨m', 4 * a, bits, Function.curry home, node, name, debt, fun _ => (τ.fall default).tag false, comp⟩,
    ⟨hbits, home.injective, node.injective, name.injective, debt.injective, fun s => ?_⟩, rfl,
    words.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩
  exact (((τ.fall s).width_le_areas (hm s) ..).trans hK).trans_eq
    ((Fintype.card_congr (τ.fall s).area).trans (Fintype.card_fin _))

variable {S} {ν : D.Names S τ.lam} (hν : ν.Short a)
include hν

omit h in
/-- The names of the shares fit into `areas a τ.b m` regions. -/
theorem width_le (s) : ((D.coding τ ν).fall s).width (D.coding τ ν).b (D.coding τ ν).l ≤ areas a τ.b m :=
  (congrArg ((τ.fall s).width τ.b) hν.l).trans_le ((τ.fall s).width_le_areas (hm s) ..)

/-- The bounds by `M` that `Laws.holds` assumes. -/
theorem bounds {M : ℕ} (hM : Fintype.card C.Chunk ^ areas a τ.b m ≤ M) :
    2 ≤ M ∧ 3 ^ (D.coding τ ν).m ≤ M ∧ Fintype.card (Nd × (D.coding τ ν).J) ≤ M ∧ (D.coding τ ν).b ≤ M ∧
      Fintype.card (D.coding τ ν).Sr ≤ M ∧
      ∀ s, Fintype.card C.Chunk ^ ((D.coding τ ν).fall s).width (D.coding τ ν).b (D.coding τ ν).l ≤ M := by
  have two := h.two_le
  have := le_areas a τ.b m
  exact (D.coding τ ν).bounds hM (show τ.b < _ by omega) h.nodes.mono
    ((CardLe.of_card_le two (le_pow_of_le_two_pow two (k := 4) (by decide : Fintype.card Srt ≤ _))).mono)
    (hν.m.trans (Nat.pow_le_pow_right (by omega) (by omega))) (width_le hm hν)

/-- A form of Lemma 25.20(d): the loss of the hybrids is a power of the number of chunks. -/
theorem count_le : (D.coding τ ν).setting.count ≤ Fintype.card C.Chunk ^ (5 * areas a τ.b m) := by
  have two := h.two_le
  have := h.pos
  have := le_areas a τ.b m
  have key {α : Type} {_ : Fintype α} {e : ℕ} (hα : Fintype.card α ≤ 2 ^ e) (he : e ≤ areas a τ.b m := by omega) :
      CardLe (Fintype.card C.Chunk) α (areas a τ.b m) := (CardLe.of_card_le two (le_pow_of_le_two_pow two hα)).mono he
  refine (D.coding τ ν).count_le (h.geo S) (by omega) h.nodes.mono (key (by decide : Fintype.card Srt ≤ 2 ^ 4))
    (key (e := 6) (card_frame.trans_le (by decide))) (key (e := τ.b + 11) ((D.coding τ ν).card_letter_le.trans ?_))
    (hν.m.trans (Nat.pow_le_pow_right (by omega) (by omega))) (width_le hm hν)
  have : τ.b < 2 ^ τ.b := Nat.lt_two_pow_self
  change Fintype.card Srt * (4 + 2 + (1 + 8 * τ.b) + 6 * (τ.b + 1)) + 2 * Fintype.card (Srt × Fin 7 × Form) +
    3 * Fintype.card Frame ≤ _
  rw [card_frame, show Fintype.card Srt = 14 by decide, show Fintype.card (Srt × Fin 7 × Form) = 490 from by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, show Fintype.card Form = 5 by decide], pow_add]
  omega

end Few

end Data

end Pke.IndependentFactors.Lane
