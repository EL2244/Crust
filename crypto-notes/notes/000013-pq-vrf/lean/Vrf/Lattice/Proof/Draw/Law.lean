import Vrf.Lattice.Proof.Draw.Plan
import Vrf.Math.Streams.Refill
import Vrf.Math.TableGauss.Proof.State
/-! # The law of the draw -/
noncomputable section
namespace Vrf.Lattice.Draw
open Classical Common Vrf.Streams Vrf.Lattice.Streams Real Finset
open TableGauss (table mask read)
variable {α β γ : Type} {W : PMF α} {w w' : ℕ}

theorem reads_both {r : (ℕ → α) → β} {r' : (ℕ → α) → γ} {p : PMF β} {p' : PMF γ} (h : Reads W w r p) (h' : Reads W w' r' p') :
    Reads W (w + w') (fun f => (r f, r' fun i => f (w + i))) (both p p') := h.bind fun b => h'.map (b, ·)
theorem reads_vec {r : (ℕ → α) → ℤ} {p : PMF ℤ} (h : Reads W w r p) (n : ℕ) :
    Reads W (w * 256 * n) (fun f => Vec.of n fun k => r fun i => f (w * k + i)) (vecLaw p n) :=
  ((h.each 256).each n).congr rfl (fun f => funext fun j => funext fun u => congrArg r (funext fun i => congrArg f (by ring))) rfl
theorem reads_blocks {r : (ℕ → α) → ℤ} {p : PMF ℤ} (h : Reads W w r p) (m n : ℕ) :
    Reads W (w * 256 * n * m) (fun f => Blocks.of m n fun k => r fun i => f (w * k + i)) (blocksLaw p m n) :=
  ((reads_vec h n).each m).congr rfl
    (fun f => funext fun a => funext fun j => funext fun u => congrArg r (funext fun i => congrArg f (by ring))) rfl

variable (P : Params)
theorem anyWord_eq : anyWord P.coin = (unif (Fin (2 ^ (8 * P.coin)))).map Fin.val := by
  have : ∀ (a b : ℕ) [Nonempty (Fin a)] [Nonempty (Fin b)], a = b → (unif (Fin a)).map Fin.val = (unif (Fin b)).map Fin.val := by
    rintro a _ _ _ rfl; rfl
  exact this _ _ (by rw [pow_mul]; rfl)
theorem reads_gauss (ν : ℝ) : Reads (anyWord P.coin) 1 (fun f => gaussOf P ν (f 0)) (table (8 * P.coin) ν) :=
  (Reads.one.map (gaussOf P ν)).congr rfl (fun _ => rfl) (by rw [anyWord_eq, PMF.map_comp]; rfl)
theorem reads_mask (ν : ℝ) (l : ℤ) :
    Reads (anyWord P.coin) 2 (fun f => gaussOf P ν (f 0) + l * gaussOf P ν (f 1)) (mask (table (8 * P.coin) ν) l) :=
  ((reads_gauss P ν).bind fun b => (reads_gauss P ν).map (b + l * ·)).congr rfl (fun _ => rfl) <| ext_mean fun g => by
    simp only [mask, conv, mean_bind, mean_bind', mean_pure', mean_map]

/-- Steps 1 and 3 as functions of the sequence of coins. -/
def fromCoins (f : ℕ → ℕ) : State P × (Fin P.T → ℕ) :=
  let g (i : ℕ) := gaussOf P P.var (f i)
  let mask (lam start i : ℕ) := g (start + 2 * i) + lam * g (start + 2 * i + 1)
  ((fun j => 2 * gaussOf P (P.var / (4 * P.κ)) (f j), .of _ g P.T, .of _ _ (mask P.L1.lam (P.T + 256 * P.n0)),
    .of _ _ (mask P.L2.lam (P.T + 256 * P.n0 + 512 * (P.L1.ℓ + 1) * P.n1))), fun j => f (P.draws + j))
/-- The law of the state that the tables give. -/
def tabled : PMF (State P) := parts P ((table (8 * P.coin) (P.var / P.κ / 4)).map (2 * ·)) (table (8 * P.coin) P.var)
  (mask (table (8 * P.coin) P.var) P.L1.lam) (mask (table (8 * P.coin) P.var) P.L2.lam)

theorem reads_all : Reads (anyWord P.coin) (P.draws + P.T) (fromCoins P) (both (tabled P) (each _ fun _ => anyWord P.coin)) := by
  refine (reads_both (reads_both (((reads_gauss P (P.var / P.κ / 4)).map (2 * ·)).each P.T) (reads_both (reads_vec (reads_gauss P P.var) P.n0)
    (reads_both (reads_blocks (reads_mask P P.var P.L1.lam) _ P.n1) (reads_blocks (reads_mask P P.var P.L2.lam) _ P.n2))))
    (Reads.one.each P.T)).congr (by rw [Params.draws]; ring) (fun f => ?_) rfl
  refine Prod.ext (Prod.ext (funext fun j => ?_) (Prod.ext (funext fun i => funext fun u => ?_)
    (Prod.ext (funext fun a => funext fun i => funext fun u => ?_) (funext fun a => funext fun i => funext fun u => ?_))))
    (funext fun j => congrArg f (by rw [Params.draws]; ring))
  · simp only [fromCoins, one_mul, add_zero, div_div, mul_comm (P.κ : ℝ) 4]
  · exact congrArg (gaussOf P _ <| f ·) (by ring)
  all_goals exact congrArg₂ (fun a b => gaussOf P _ (f a) + _ * gaussOf P _ (f b)) (by ring) (by ring)

theorem place_lt {m n : ℕ} (a : Fin m) (i : Fin n) (u : Fin 256) : 0 + 256 * n * a + 256 * i + u < 256 * (m * n) := by
  have := a.isLt
  have := i.isLt
  have := u.isLt
  have : n * (a + 1) ≤ n * m := Nat.mul_le_mul_left _ (by omega)
  nlinarith

theorem fromCoins_congr {f f' : ℕ → ℕ} (h : ∀ i < P.draws + P.T, f i = f' i) : fromCoins P f = fromCoins P f' := by
  have e : 512 * (P.L1.ℓ + 1) * P.n1 = 512 * ((P.L1.ℓ + 1) * P.n1) := by ring
  refine Prod.ext (Prod.ext (funext fun j => ?_) (Prod.ext (funext fun i => funext fun u => ?_)
    (Prod.ext (funext fun a => funext fun i => funext fun u => ?_) (funext fun a => funext fun i => funext fun u => ?_))))
    (funext fun j => h _ (by omega))
  · exact congrArg (2 * gaussOf P _ ·) (h _ (by omega))
  · exact congrArg (gaussOf P _) (h _ (by rw [Params.draws]; omega))
  all_goals
    have := place_lt a i u
    exact congrArg₂ (fun a b => gaussOf P _ a + _ * gaussOf P _ b) (h _ (by rw [Params.draws]; omega))
      (h _ (by rw [Params.draws]; omega))

theorem drawn_eq (hc : Coins) (hP : Long P) : drawn P = both (tabled P) (each _ fun _ => anyWord P.coin) := by
  rw [← (reads_all P).law fun _ => 0, iid_eq, ← (hc P hP).1, PMF.map_comp, PMF.map_comp, drawn]
  exact congrArg (PMF.map · _) (funext fun s => fromCoins_congr P (f := coin P s)
    (f' := fun i => if h : i < P.draws + P.T then coin P s i else 0) fun i hi => by rw [dif_pos hi])

theorem statDist_copies {p p' : PMF β} {ε : ℝ} (h : statDist p p' ≤ ε) (n : ℕ) :
    statDist (each n fun _ => p) (each n fun _ => p') ≤ n * ε := by
  refine (statDist_each ..).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; gcongr

theorem adds_of (hc : Coins) : Adds := fun P c z m₁ m₂ hP h => by
  have Λ : ∀ M : Masked, (M.Λ : ℝ) = 1 + ((M.lam : ℤ) : ℝ) ^ 2 := fun M => by simp [Masked.Λ]
  rw [Close, drawn_eq P hc hP]
  refine (statDist_both ..).trans ?_
  rw [statDist_self, add_zero, tabled, exact, Λ, Λ]
  refine ((statDist_both ..).trans <| add_le_add (statDist_copies h.1 _) <| (statDist_both ..).trans <|
    add_le_add (statDist_copies (statDist_copies h.2.1 256) _) <| (statDist_both ..).trans <|
    add_le_add (statDist_copies (statDist_copies (statDist_copies h.2.2.1 256) _) _)
      (statDist_copies (statDist_copies (statDist_copies h.2.2.2 256) _) _)).trans_eq ?_
  push_cast; ring

theorem vecLaw_apply (p : PMF ℤ) (n : ℕ) (y : Vec n) : vecLaw p n y = ∏ x : Fin n × Fin 256, p (y x.1 x.2) := by
  rw [Fintype.prod_prod_type]
  exact (Gauss.each_eq _ _ _).trans (prod_congr rfl fun i _ => Gauss.each_eq _ _ _)
theorem blocksLaw_apply (p : PMF ℤ) (m n : ℕ) (y : Blocks m n) :
    blocksLaw p m n y = ∏ x : Fin m × Fin n × Fin 256, p (y x.1 x.2.1 x.2.2) := by
  rw [Fintype.prod_prod_type]
  exact (Gauss.each_eq _ _ _).trans (prod_congr rfl fun i _ => vecLaw_apply _ _ _)

theorem byWeight : ByWeight := fun P hν hκ => by
  have Λ : ∀ M : Masked, (M.Λ : ℝ) = 1 + ((M.lam : ℤ) : ℝ) ^ 2 := fun M => by simp [Masked.Λ]
  have ν0 : (0 : ℝ) < P.var := by exact_mod_cast hν
  obtain ⟨K, hK, h⟩ := TableGauss.byWeight (widths P) (Fin P.T) (Fin P.n0 × Fin 256) (Fin (P.L1.ℓ + 1) × Fin P.n1 × Fin 256)
    (Fin (P.L2.ℓ + 1) × Fin P.n2 × Fin 256) ν0 (by exact_mod_cast hκ : (0 : ℝ) < P.κ)
  refine ⟨K, hK, fun y => ?_⟩
  have e := h (y.1, fun x => y.2.1 x.1 x.2, fun x => y.2.2.1 x.1 x.2.1 x.2.2, fun x => y.2.2.2 x.1 x.2.1 x.2.2)
  rw [TableGauss.exact, TableGauss.parts_apply] at e
  rw [exact, parts, Λ, Λ]
  simp only [both, TableGauss.pair_apply, vecLaw_apply, blocksLaw_apply, Gauss.each_eq]
  refine e.trans ?_
  rw [TableGauss.weight]
  congr 4
  have l₁ : (0 : ℝ) < 1 + (P.L1.lam : ℝ) ^ 2 := by positivity
  have l₂ : (0 : ℝ) < 1 + (P.L2.lam : ℝ) ^ 2 := by positivity
  simp only [widths, Lattice.inner, Vec.inner, Params.S, Masked.Λ, Fintype.sum_prod_type, ← sq]
  push_cast
  field_simp

theorem sets_of (hc : Coins) (hs : Streams.Sets) : Sets := by
  have k := TableGauss.setKinds
  have a (P : Params) (hP : P ∈ [cat1, cat3, cat5, tight]) {c z m₁ m₂} := adds_of hc P c z m₁ m₂ (hs.1 P hP)
  have w1 : widths cat1 = TableGauss.one := by simp [widths, cat1, TableGauss.one]
  have w3 : widths cat3 = TableGauss.three := by simp [widths, cat3, TableGauss.three]
  have w5 : widths cat5 = TableGauss.five := by simp [widths, cat5, TableGauss.five]
  have w9 : widths tight = TableGauss.wide := by simp [widths, tight, cat1, TableGauss.wide]
  set_option exponentiation.threshold 500 in
  exact ⟨(a cat1 (by simp) (w1 ▸ k.1)).trans (by norm_num [cat1]), (a cat3 (by simp) (w3 ▸ k.2.1)).trans (by norm_num [cat3]),
    (a cat5 (by simp) (w5 ▸ k.2.2.1)).trans (by norm_num [cat5]),
    (a tight (by simp) (w9 ▸ k.2.2.2)).trans (by norm_num [tight, cat1])⟩
end Vrf.Lattice.Draw
