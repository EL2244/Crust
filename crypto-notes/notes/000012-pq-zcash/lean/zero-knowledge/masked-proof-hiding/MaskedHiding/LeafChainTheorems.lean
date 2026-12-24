import MaskedHiding.ChainMass
import MaskedHiding.LeafStatements
import MaskedHiding.LongCoinBounds
/-! The chain: long messages take several calls, one further key word is sent, coins are squeezed.
The main statements for the written-out leaf on this chain. -/
open Finset Classical
noncomputable section
namespace MaskedHiding.HidingStatements
open Reproofs Law MaskedHiding LeafRounds

/-- any block counts b i ≥ 1 are realised: message i takes the calls from a i to a (i + 1) - 1 -/
theorem chain_blocks {Val Co Nn Sn St Sp : Type} (c : Chunk Val Co Nn Sn St Sp) (b : ℕ → ℕ) (hb : ∀ i, 0 < b i) :
    let a := fun i => ∑ k ∈ range i, b k
    (∀ j, c.last j ↔ ∃ i, j + 1 = a (i + 1)) →
      ∀ i, c.First (a i) ∧ c.last (a (i + 1) - 1) ∧ ∀ j < b i, c.cnt (a i + j) = i := by
  intro a h
  have s : ∀ i, a (i + 1) = a i + b i := fun i => sum_range_succ _ _
  have mono : StrictMono a := strictMono_nat_of_lt_succ fun i => by have := s i; have := hb i; omega
  have l : ∀ i, c.last (a (i + 1) - 1) := fun i => (h _).mpr ⟨i, by have := s i; have := hb i; omega⟩
  have st : ∀ i, c.cnt (a i) = i → ∀ j < b i, c.cnt (a i + j) = i := fun i e j => by
    induction j with
    | zero => exact fun _ => e
    | succ j ih =>
      intro k
      rw [← add_assoc, c.cnt_succ, if_neg, ih (by omega)]
      rw [h]; rintro ⟨t, e⟩
      have := mono.lt_iff_lt.mp (show a i < a (t + 1) by omega)
      have := mono.lt_iff_lt.mp (show a (t + 1) < a (i + 1) by have := s i; omega)
      omega
  have z : ∀ i, c.cnt (a i) = i := fun i => by
    induction i with
    | zero => rfl
    | succ i ih =>
      have e : a (i + 1) - 1 = a i + (b i - 1) := by have := s i; have := hb i; omega
      rw [show a (i + 1) = a (i + 1) - 1 + 1 by have := s i; have := hb i; omega, c.cnt_succ, if_pos (l i), e,
        st i ih _ (by have := hb i; omega)]
  refine fun i => ⟨fun j e => ?_, l i, st i (z i)⟩
  rcases i with _ | i
  · cases e
  · exact (h _).mpr ⟨i, e.symm⟩

variable {F L K : Type} [Field F] [Field L] [Field K] [Algebra (ZMod 2) F] [Algebra F K] [Algebra F L]
  [Algebra (ZMod 2) K] [Finite F] [Finite L] [Finite K] [IsScalarTower (ZMod 2) F K]
/-- the type Sched.Msg -/
abbrev LMsg (P : Prog F K) (L M J : Type) := P.Wds L ⊕ M ⊕ (J → Option (LeafRounds.Col P.shape F L K))
variable {X P0 Val Co M T Nn Sn St Wd Dg Rc J Sp B Rq' NS NF Wd' Dg' : Type} [Fintype T] [LinearOrder Nn] [Fintype J]
  [Finite Dg] [Fintype B] (P : X → Prog F K) (st : X → Fin 8 → K)
  (Z : (P0 → Val) → ∀ x, Sched (P x) L J Co M T Nn Sn St (Fin 5 → K))
  (c : (P0 → Val) → X → Chunk Val Co Nn Sn St Sp)
  (Hs : (P0 → Val) → ∀ x, Hsh (LMsg (P x) L M J × Sp) Val Nn St Wd J (LeafRounds.Col (P x).shape F L K) (Fin 5 → K) Dg Rc)

/-- the leaf for (format, statement) x on the chain, under the table H₀ of the other tags -/
def leafC (H0 : P0 → Val) (x : X) : Iop (P x).Tb (Sp × Mask (P x).shape F L K) (LMsg (P x) L M J × Sp) Val
    Nn Sn St J (LeafRounds.Col (P x).shape F L K) (Fin 5 → K) := (c H0 x).iop ((Z H0 x).iop (st x))

/-- sizes, key and salts; the step is one call, and it absorbs (e₂, e₁, e₃) alone -/
structure LeafC (n : ℕ) : Prop where
  hF : Nat.card F = 2 ^ 16
  hK : Nat.card K = 2 ^ 128
  hT : Fintype.card T ≤ 31
  hD : Nat.card Dg = 2 ^ 256
  hn : Fintype.card J ≤ n
  built : ∀ H0 x, (Z H0 x).Built
  fits : ∀ H0 x, (c H0 x).Fits ((Z H0 x).iop (st x))
  step : ∀ H0 x, ∃ enc : K × K × K ↪ Wd, (c H0 x).Alone (Hs H0 x) (c H0 x).s fun m => enc (m.elim Prod.snd 0)

variable {P st Z c Hs} {n N d T' C' Tq C : ℕ} (h : LeafC P st Z c Hs n)
include h
theorem leaf_chain_premises (H0 x) : (leafC P st Z c H0 x).Hyp (1 / 2 ^ 640) ∧
    (leafC P st Z c H0 x).HypWI (1 / 2 ^ 640) ∧
    Mass (leafC P st Z c H0 x) (Hs H0 x) (c H0 x).s (1 / 2 ^ 384) := by
  have k := leaf_premises h.hF h.hK (Z H0 x) h.hT (h.built H0 x) (st x)
  obtain ⟨enc, a⟩ := h.step H0 x
  exact ⟨Chunk.hyp _ (h.fits H0 x) k.1, Chunk.hypWI _ (h.fits H0 x) k.2.1, Chunk.mass _ a
    ((h.fits H0 x).s ▸ k.2.2 _ ⟨enc, fun _ _ _ _ _ _ => rfl⟩)⟩

/-- H is any fixed function -/
theorem wi_true_leaf_chain {Out : Type} (H : Pts P0 St Wd Sn Nn → Val) :
    let I := leafC P st Z c fun p => H (.inl p)
    ∀ 𝒜 : Adv _ Val _ Rc Out, 𝒜.Reqs N →
      SD (WI I Hs H false 𝒜) (WI I Hs H true 𝒜) ≤ √(2 * (N * (n * (1 / 2 ^ 384)))) :=
  fun 𝒜 hN => wi_true_coins (m := fun _ => 1 / 2 ^ 640) (e := n * (1 / 2 ^ 384)) _ Hs
    (fun x => (leaf_chain_premises h _ x).2.1) (by positivity)
    (fun _ => n_delta h.hD h.hn) H 𝒜 hN

variable [Finite NS] [Finite NF] [Finite Wd'] [Nonempty Wd'] [Finite Dg'] [Finite X]
theorem seeded_pattern_leaf_chain {Pt Val' D₁ Ws Sl : Type} [Finite D₁] [Nonempty D₁] [Finite Ws] [Nonempty Ws]
    [Finite Sl] [Nonempty Sl] (H : Pts P0 St Wd Sn Nn → Val) :
    let I := leafC P st Z c fun p => H (.inl p)
    ∀ cut, Cut I cut → ∀ (𝒜 ψ) (t : Pt → Val') (name o dg) (two : Rq' → Σ x, Bool → {w // (I x).R w})
      (G : Wd' → Wd' → Dg' → D₁ × Ws) (sl : Ws → Sl),
    let g : Bool → QSeeded B Unit Pt Val' Rq' Rc NS NF Wd' (Rq I) Dg' (D₁ × Sl) := fun b =>
      ⟨ret (), 𝒜, ψ, fun _ => t, name, o, fun q => ⟨(two q).1, (two q).2 b⟩, fun _ => dg, fun _ => seedAtt I Hs cut H⟩
    ‖ψ‖ = 1 → 𝒜.Total d T' C' N →
    𝒜.Always (fun q' q => (g false).tri q' = (g false).tri q ↔ (g true).tri q' = (g true).tri q) [] →
    |(g false).real G sl - (g true).real G sl| ≤ √(2 * (N * (n * (1 / 2 ^ 384))))
      + ((g false).prfs G sl + (g false).col) + ((g true).prfs G sl + (g true).col) :=
  fun _ hc 𝒜 ψ t name o dg two G sl => seeded_pattern_whole (m := fun _ => 1 / 2 ^ 640)
    (e := n * (1 / 2 ^ 384)) _ Hs hc (fun x => (leaf_chain_premises h _ x).2.1)
    (by positivity) (fun _ => n_delta h.hD h.hn) H 𝒜 ψ t name o dg two G sl

variable [Finite P0] [Finite St] [Finite Wd] [Finite Sn] [Finite Nn] [Finite Val] [Nonempty Val]
/-- two forms: the plain one, and the one for late queries, which adds the chance that more than k names share a digest -/
theorem seeded_wi_leaf_chain {Tag : Type} [Finite Tag] :
    let R := fun x (u : (P x).Tb) => (P x).Valid (st x) ((P x).wit u)
    let I := leafC P st Z c
    ∀ cut, (∀ H0, Cut (D := Tag → Val) (I H0) cut) →
    ∀ g : QRom B (Pts P0 St Wd Sn Nn) Val Rq' Rc NS NF Wd' (Σ x, {w // R x w}) Dg' Tag,
    g.att = attH R I Hs cut → ‖g.ψ‖ = 1 → g.A.Total d T' C' N → g.A.Early Tq C 0 0 →
    let up : ℝ := Nat.card (NS ⊕ NF) * (Nat.card Wd' : ℝ)⁻¹
    let δ : ℝ := 1 / 2 ^ 384
    let Δ := |g.real - g.ideal (fun _ => none) rdH (simH R I Hs)|
    Δ ≤ 2 * √(d * (T' * up)) + (C' + N) * up + g.col
      + √(2 * N * (n * δ)) + 2 * √(2 * N * (Tq + C + 2 * N) * δ) ∧
    ∀ k : ℕ, let kp : ℝ := k * (Nat.card Wd' : ℝ)⁻¹
      Δ ≤ 4 * √(d * (Tq * up)) + (2 * C + N) * up + (2 * √(d * (T' * kp)) + C' * kp)
        + g.chance (fun H q => (g.name q, g.o q, g.dg H (g.inp q))) (g.Many k) + g.col
        + (√(2 * (N * (n * δ))) + 2 * √(2 * (N * ((Tq + C + N) * δ)))) := by
  intro R I cut hc g a b c' e
  have u : ∀ H0, under R I H0 = I H0 := fun _ => rfl
  have h1 : ∀ H0, Cut (under R I H0) cut := fun H0 => by rw [u]; exact hc H0
  have h2 : ∀ H0 x, (under R I H0 x).Hyp (1 / 2 ^ 640) := fun H0 x => by
    rw [u]; exact (leaf_chain_premises h H0 x).1
  have h3 : ∀ H0 x, Mass (under R I H0 x) (Hs H0 x) (I H0 x).s (1 / 2 ^ 384) := fun H0 x => by
    rw [u]; exact (leaf_chain_premises h H0 x).2.2
  exact ⟨sim_bound_long (m := fun _ => 1 / 2 ^ 640) (e := n * (1 / 2 ^ 384)) R I Hs h1 h2 (by positivity) (fun _ => n_delta h.hD h.hn)
    (by positivity) h3 g a b c' e, fun k => seeded_wi_late_long (m := fun _ => 1 / 2 ^ 640) (e := n * (1 / 2 ^ 384)) R I Hs h1 h2
    (by positivity) (fun _ => n_delta h.hD h.hn) (by positivity) h3 g a b c' e k⟩
end MaskedHiding.HidingStatements
