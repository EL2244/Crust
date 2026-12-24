import BlockCiphers.LargeSBoxes.Notions
import BlockCiphers.SumsOfProducts.NormalForm.SplitAndExchange
import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding

/-! Cutting the chain into K segments and summing over the values at the cuts writes each bit of a tag as a sum of
products of K lookups. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.LargeSBoxes
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical
variable {u R K : ℕ}

def fmRun (S : SBox u) (R o : ℕ) (s : V u) (w : ℕ → V u) : ℕ → V u
  | 0 => s
  | m + 1 => if o + m < R then S (fmRun S R o s w m + w m) else fmRun S R o s w m
def fmExt (a : Fin R → V u) (m : ℕ) : V u := if h : m < R then a ⟨m, h⟩ else 0
def fmPrev (i : Fin K → V u) : ℕ → V u
  | 0 => 0
  | g + 1 => fmExt i g
def fmPtr (K : ℕ) (a : Fin R → V u) (G : Fin K) : V (K * u) :=
  fun p => fmExt a (G.1 * K + (finProdFinEquiv.symm p).1.1) (finProdFinEquiv.symm p).2
def fmWords (p : V (K * u)) : ℕ → V u := fmExt fun (t : Fin K) (l : Fin u) => p (finProdFinEquiv (t, l))

theorem fm_ext (a : Fin R → V u) (i : Fin R) : fmExt a i.1 = a i := dite_eq_left i.2

theorem fm_words (a : Fin R → V u) (G : Fin K) (t : ℕ) (h : t < K) : fmWords (fmPtr K a G) t = fmExt a (G.1 * K + t) :=
  (fm_ext _ ⟨t, h⟩).trans (funext fun l =>
    congrArg (fun q : Fin K × Fin u => fmExt a (G.1 * K + q.1.1) q.2) (finProdFinEquiv.symm_apply_apply (⟨t, h⟩, l)))

theorem fm_split (S : SBox u) (y w : ℕ → V u) (o : ℕ) : ∀ m, (∀ t < m, w t = y (o + t)) →
    fmRun S R o (fmRun S R 0 0 y o) w m = fmRun S R 0 0 y (o + m)
  | 0, _ => rfl
  | m + 1, h => by
    have ih := fm_split S y w o m fun t ht => h t (by omega)
    show (if o + m < R then S (fmRun S R o _ w m + w m) else fmRun S R o _ w m) =
      if 0 + (o + m) < R then S (fmRun S R 0 0 y (o + m) + y (o + m)) else fmRun S R 0 0 y (o + m)
    rw [ih, h m (by omega), Nat.zero_add]

theorem fm_stop (S : SBox u) (y : ℕ → V u) : ∀ m, fmRun S R 0 0 y (R + m) = fmRun S R 0 0 y R
  | 0 => rfl
  | m + 1 => (ite_eq_right (show ¬0 + (R + m) < R by omega)).trans (fm_stop S y m)

theorem fm_fold (S : SBox u) (y : ℕ → V u) : ∀ n, n ≤ R → Fin.foldl n (fun s i => S (s + y i.1)) 0 = fmRun S R 0 0 y n
  | 0, _ => Fin.foldl_zero _ _
  | n + 1, h => by
    rw [Fin.foldl_succ_last]
    exact (congrArg (fun s => S (s + y n)) (fm_fold S y n (by omega))).trans (ite_eq_left (show 0 + n < R by omega)).symm

theorem fm_cbc (S : SBox u) (a : Fin R → V u) (h : R ≤ K * K) : cbcChain S a = fmRun S R 0 0 (fmExt a) (K * K) := by
  obtain ⟨m, e⟩ := Nat.exists_eq_add_of_le h
  rw [e, fm_stop, ← fm_fold S _ R le_rfl]
  exact congrArg (fun f => Fin.foldl R f 0) (funext fun s => funext fun i => by rw [fm_ext])

theorem fm_step (S : SBox u) (a : Fin R → V u) (G : Fin K) :
    fmRun S R (G.1 * K) (fmRun S R 0 0 (fmExt a) (G.1 * K)) (fmWords (fmPtr K a G)) K = fmRun S R 0 0 (fmExt a) ((G.1 + 1) * K) := by
  rw [fm_split S _ _ _ K (fm_words a G), Nat.succ_mul]

theorem fm_uniq (S : SBox u) (a : Fin R → V u) (i : Fin K → V u)
    (h : ∀ G : Fin K, fmRun S R (G.1 * K) (fmPrev i G.1) (fmWords (fmPtr K a G)) K = i G) :
    ∀ g, g ≤ K → fmPrev i g = fmRun S R 0 0 (fmExt a) (g * K)
  | 0, _ => by rw [Nat.zero_mul]; rfl
  | g + 1, l => by
    have ih := fm_uniq S a i h g (by omega)
    have e := h ⟨g, l⟩
    have s := fm_step S a ⟨g, l⟩
    dsimp only at e s
    rw [ih, s] at e
    exact (fm_ext i ⟨g, l⟩).trans e.symm

theorem fm_true (S : SBox u) (a : Fin R → V u) : ∀ g, g ≤ K →
    fmPrev (fun G : Fin K => fmRun S R 0 0 (fmExt a) ((G.1 + 1) * K)) g = fmRun S R 0 0 (fmExt a) (g * K)
  | 0, _ => by rw [Nat.zero_mul]; rfl
  | g + 1, l => fm_ext (fun G : Fin K => fmRun S R 0 0 (fmExt a) ((G.1 + 1) * K)) ⟨g, l⟩

theorem fm_proj (m : ℕ) (l : Fin u) : IsProj fun a : Fin R → V u => fmExt a m l := by
  by_cases h : m < R
  · have e : (fun a : Fin R → V u => fmExt a m l) = fun a => a ⟨m, h⟩ l := funext fun a => congrFun (fm_ext a ⟨m, h⟩) l
    rw [e]; fun_prop
  · have e : (fun a : Fin R → V u => fmExt a m l) = fun _ => 0 := funext fun a => congrFun (dite_eq_right h) l
    rw [e]; exact IsProj.const _

theorem cutChainStep : CutChainStep := fun u R K b hK hR => by
  refine ⟨Fin K → V u, inferInstance, K * u, fun a _ G => fmPtr K a G,
    fun S i G p => if fmRun S R (G.1 * K) (fmPrev i G.1) (fmWords p) K = i G ∧ fmPrev i K b = 1 then 1 else 0, ?_, le_rfl, ?_, fun S a => ?_⟩
  · have c : Fintype.card (V u) = 2 ^ u := by simp
    rw [Fintype.card_fun, c, Fintype.card_fin, ← pow_mul, mul_comm]
  · exact IsProj.hasCirc (IsProj.pi fun _ => IsProj.pi fun G => IsProj.pi fun p => fm_proj _ _)
  · rw [Finset.sum_eq_single (fun G : Fin K => fmRun S R 0 0 (fmExt a) ((G.1 + 1) * K))]
    · have t := fm_true (K := K) S a K le_rfl
      rw [← fm_cbc S a hR] at t
      show cbcChain S a b = _
      rcases F2.eq_zero_or_one (cbcChain S a b) with z | z
      · rw [z]
        refine (Finset.prod_eq_zero (Finset.mem_univ ⟨0, hK⟩) (ite_eq_right fun h => ?_)).symm
        have h2 := h.2
        rw [t, z] at h2
        exact absurd h2 (by decide)
      · rw [z]
        refine (Finset.prod_eq_one fun G _ => ite_eq_left ⟨?_, (congrFun t b).trans z⟩).symm
        rw [fm_true S a G.1 G.2.le]
        exact fm_step S a G
    · intro i _ ne
      by_contra nz
      refine ne (funext fun G => (fm_ext i G).symm.trans (fm_uniq S a i (fun G => ?_) (G.1 + 1) G.2))
      by_contra n
      exact nz (Finset.prod_eq_zero (Finset.mem_univ G) (ite_eq_right fun h => n h.1))
    · exact fun h => absurd (Finset.mem_univ _) h

end BlockCiphers.LargeSBoxes
