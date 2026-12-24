import NodeHiding.IopDefinition
/-! Causality: message i reads the coins below i only. -/
open Finset Classical Polynomial
noncomputable section
namespace NodeHiding
open Reproofs Law MaskedHiding
variable {K F : Type} [Field K] [Field F] [Algebra K F] (S : Setup K F) (P : Circ F)
local notation "ι" => algebraMap K F

def Ag (n : ℕ) (c c' : ℕ → Coin F) : Prop := ∀ j < n, c j = c' j

theorem eqn_congr {n : ℕ} {y y' : ℕ → F} (h : ∀ i < n, y i = y' i) : eqn n y = eqn n y' :=
  funext fun _ => prod_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]
theorem ext_congr {n : ℕ} {y y' : ℕ → F} (h : ∀ i < n, y i = y' i) : ext n y = ext n y' := by
  funext A p; simp only [ext, eqn_congr h]
theorem lin_congr {n : ℕ} {y y' : ℕ → F} (h : ∀ i < n, y i = y' i) : lin n y = lin n y' := by
  funext A p; simp only [lin, ext_congr h]

variable {n : ℕ} {c c' : ℕ → Coin F} (h : Ag n c c') (W : ℕ → ℕ → K) (G : ℕ → F)
include h
theorem Ag.mono {m : ℕ} (hm : m ≤ n) : Ag m c c' := fun j hj => h j (by omega)
theorem Ag.ρ (l : 1 ≤ n) : ρ c = ρ c' := by unfold NodeHiding.ρ; rw [h 0 l]
theorem Ag.η (l : 1 ≤ n) : η c = η c' := by unfold NodeHiding.η; rw [h.ρ l]
theorem Ag.rr (l : 1 ≤ n) : rr S c = rr S c' := by funext e; unfold NodeHiding.rr; rw [h.ρ l]
theorem Ag.z (l : 2 ≤ n) : z c = z c' := by unfold NodeHiding.z; rw [h 1 l]
theorem Ag.y {e : ℕ} (l : 2 + e ≤ n) : ∀ i < e, y c i = y c' i := fun i hi => by
  unfold NodeHiding.y; rw [h _ (by omega)]
theorem Ag.ys {a e : ℕ} (l : 2 + a + e ≤ n) : ∀ i < e, sh a (NodeHiding.y c) i = sh a (NodeHiding.y c') i := fun i hi => by
  unfold sh NodeHiding.y; rw [h _ (by omega)]
theorem Ag.lam1 (l : 23 ≤ n) : lam1 c = lam1 c' := by unfold NodeHiding.lam1; rw [h 22 l]
theorem Ag.α (l : 24 ≤ n) : α c = α c' := by unfold NodeHiding.α; rw [h 23 l]
theorem Ag.αl (l : 24 ≤ n) : αl c = αl c' := by funext e; unfold NodeHiding.αl; rw [h.α l]
theorem Ag.ℓ {e : ℕ} (l : 24 + e ≤ n) : ∀ i < e, ℓ c i = ℓ c' i := fun i hi => by
  unfold NodeHiding.ℓ; rw [h _ (by omega)]
theorem Ag.lam2 (l : 33 ≤ n) : lam2 c = lam2 c' := by unfold NodeHiding.lam2; rw [h 32 l]
theorem Ag.ς (l : 34 ≤ n) : ς c = ς c' := by funext e; unfold NodeHiding.ς; rw [h 33 l]
theorem Ag.ϑ {e : ℕ} (l : 34 + e ≤ n) : ∀ i < e, ϑ c i = ϑ c' i := fun i hi => by
  unfold NodeHiding.ϑ; rw [h _ (by omega)]
theorem Ag.lam3 (l : 41 ≤ n) : lam3 c = lam3 c' := by unfold NodeHiding.lam3; rw [h 40 l]
theorem Ag.lz (l : 2 ≤ n) : lz S P W c = lz S P W c' := by funext κ l v; simp only [NodeHiding.lz, h.z ‹_›]
theorem Ag.va (l : 22 ≤ n) : va S P W c = va S P W c' := by
  funext κ l; simp only [NodeHiding.va, h.lz S P W (by omega), ext_congr (h.y (e := 20) (by omega))]
theorem Ag.NN (l : 24 ≤ n) : NN S P c = NN S P c' := by
  funext i j; simp only [NodeHiding.NN, h.z (by omega), h.α l, eqn_congr (h.y (e := 8) (by omega))]
theorem Ag.bb (l : 22 ≤ n) : bb c = bb c' := by
  funext u; simp only [NodeHiding.bb, eqn_congr (h.ys (a := 8) (e := 12) (by omega))]
theorem Ag.mm (l : 32 ≤ n) : mm c = mm c' := by
  funext u j
  simp only [NodeHiding.mm, eqn_congr (h.ys (a := 8) (e := 3) (by omega)), eqn_congr (h.ℓ (e := 8) (by omega))]
theorem Ag.tt (l : 33 ≤ n) : tt c = tt c' := by
  funext u j
  simp only [NodeHiding.tt, h.bb (by omega), h.mm (by omega), h.lam2 l, eqn_congr (h.ℓ (e := 8) (by omega))]
theorem Ag.Γ (l : 24 ≤ n) : Γ S P c = Γ S P c' := by
  funext u j
  simp only [NodeHiding.Γ, gam, h.η (by omega), h.α l, h.αl l, ext_congr (h.y (e := 20) (by omega)),
    ext_congr (h.ys (a := 6) (e := 14) (by omega)), eqn_congr (h.y (e := 3) (by omega))]
theorem Ag.pl (l : 32 ≤ n) (s : Finset ℕ) (hs : ∀ i ∈ s, i < 8) : ∏ e ∈ s, NodeHiding.ℓ c e = ∏ e ∈ s, NodeHiding.ℓ c' e :=
  prod_congr rfl fun i hi => h.ℓ (e := 8) (by omega) i (hs i hi)
theorem Ag.pt (l : 40 ≤ n) (s : Finset ℕ) (hs : ∀ i ∈ s, i < 6) : ∏ e ∈ s, NodeHiding.ϑ c e = ∏ e ∈ s, NodeHiding.ϑ c' e :=
  prod_congr rfl fun i hi => h.ϑ (e := 6) (by omega) i (hs i hi)
theorem Ag.WW (l : 34 ≤ n) : WW S P c = WW S P c' := by
  funext u j
  simp only [NodeHiding.WW, h.ς l, h.tt (by omega), h.Γ S P (by omega), h.lam2 (by omega),
    h.pl (by omega) (range 8) fun _ => mem_range.mp]
theorem Ag.W' (l : 40 ≤ n) : W' S P c = W' S P c' := by
  funext p; simp only [NodeHiding.W', h.WW S P (by omega), ext_congr (h.ϑ (e := 6) (by omega))]
theorem Ag.ff (l : 40 ≤ n) : ff W c = ff W c' := by
  funext p; simp only [NodeHiding.ff, ext_congr (h.ϑ (e := 6) (by omega))]
theorem Ag.GG (l : 40 ≤ n) : GG S c = GG S c' := by
  have a := h.pl (by omega) (range 8) fun _ => mem_range.mp
  have b := h.pt l (range 6) fun _ => mem_range.mp
  have : cf S c = cf S c' := by
    funext k
    rcases k with i | ⟨e, d⟩ | d | ⟨l, d⟩ | ⟨e, d⟩ | ⟨⟨⟩⟩ | ⟨e, d⟩
    · simp only [cf, a, b, h.z (by omega)]
    · simp only [cf, a, b, h.rr S (by omega), h.y (e := 20) (by omega) e e.2]
    · simp only [cf, a, b, h.lam1 (by omega)]
    · simp only [cf, a, b, h.lam1 (by omega), h.α (by omega), h.αl (by omega)]
    · simp only [cf, b, h.ℓ (e := 8) (by omega) e e.2,
        h.pl (by omega) (Ico (e + 1 : ℕ) 8) fun _ m => (mem_Ico.mp m).2]
    · simp only [cf, b, h.lam2 (by omega)]
    · simp only [cf, h.ϑ (e := 6) (by omega) e e.2, h.pt l (Ico (e + 1 : ℕ) 6) fun _ m => (mem_Ico.mp m).2]
  funext p; simp only [NodeHiding.GG, this]

theorem Ag.sent (k : Pad) (l : rnd k ≤ n) : sent S P W G c k = sent S P W G c' k := by
  rcases k with i | ⟨e, d⟩ | (_ | _) | ⟨m, d⟩ | ⟨e, d⟩ | ⟨⟨⟩⟩ | ⟨e, d⟩ <;> simp only [rnd] at l
  · simp only [NodeHiding.sent, scl, tv, h1, h.rr S l, h.η l]
  · simp only [NodeHiding.sent, scl, tv, h2, h.rr S (by omega), h.η (by omega), h.lz S P W (by omega),
      lin_congr (h.y l)]
  · simp only [NodeHiding.sent, scl, tv, h.η (by omega), h.va S P W l]
  · simp only [NodeHiding.sent, scl, tv, h.η (by omega)]
  · simp only [NodeHiding.sent, scl, tv, h.va S P W (by omega), h.lam1 l]
  · have : Zb S W c = Zb S W c' := by funext i j; simp only [Zb, h.bb (by omega)]
    simp only [NodeHiding.sent, scl, tv, hS, h.NN S P (by omega), this, lin_congr (h.ℓ l)]
  · simp only [NodeHiding.sent, scl, tv, nn, oo, h.NN S P (by omega), h.mm l, ext_congr (h.ℓ (e := 8) (by omega))]
  · simp only [NodeHiding.sent, scl, tv, hS, h.WW S P (by omega), lin_congr (h.ϑ l)]

theorem Ag.part (μ : Mask K F) : part n (view S P W c μ) = part n (view S P W c' μ) := by
  refine Vw.ext (funext fun k => ?_) ?_ ?_ ?_ ?_ ?_ <;> simp only [NodeHiding.part, view] <;> split_ifs with e <;>
    try with_reducible rfl
  · exact h.sent S P _ _ k e.le
  · simp only [ss, h.tt e.ge]
  · rw [h.GG S e.ge, h.ff _ e.ge]
  · rw [h.W' S P e.ge]
  · rw [h.ff _ (by omega), h.lam3 e.ge]
  · rw [h 41 (by omega)]

theorem Ag.bad (l : 40 ≤ n) : Bad K c ↔ Bad K c' := by
  simp only [Bad, eqn_congr (h.ϑ (e := 6) (by omega))]
theorem Ag.SpanTest (l : 33 ≤ n) : SpanTest c ↔ SpanTest c' := by
  simp only [NodeHiding.SpanTest, h.lam1 (by omega), h.lam2 l, h.mm (by omega)]
theorem Ag.live (g : Live S c n) : Live S c' n :=
  ⟨fun l => h.z l ▸ g.1 l, fun l => h.ρ (by omega) ▸ g.2.1 l, fun l => (h.SpanTest l).mp (g.2.2.1 l),
    fun l => ⟨h.lam3 l ▸ (g.2.2.2.1 l).1, fun b => (g.2.2.2.1 l).2 ((h.bad (by omega)).mpr b)⟩,
    fun l => h 41 (by omega) ▸ g.2.2.2.2 l⟩
theorem Ag.cut (g : Cut S c n) : Cut S c' n :=
  ⟨h.live S g.1, fun l => h.lam1 l ▸ g.2.1 l, fun l b => g.2.2 l ((h.bad l).mpr b)⟩
omit h

theorem Live.mono {m : ℕ} (g : Live S c n) (l : m ≤ n) : Live S c m :=
  ⟨fun a => g.1 (a.trans l), fun a => g.2.1 (a.trans l), fun a => g.2.2.1 (a.trans l),
    fun a => g.2.2.2.1 (a.trans l), fun a => g.2.2.2.2 (a.trans l)⟩
theorem Cut.mono {m : ℕ} (g : Cut S c n) (l : m ≤ n) : Cut S c m :=
  ⟨g.1.mono S l, fun a => g.2.1 (a.trans l), fun a => g.2.2 (a.trans l)⟩

theorem feed_app (e cs : List (Coin F)) : Ag cs.length (feed (e ++ cs)) (feed cs) := fun j hj => by
  simp only [feed, List.reverse_append]
  exact List.getD_append _ _ _ _ (by simpa using hj)
theorem InCut.tail {a : Coin F} {cs : List (Coin F)} (g : InCut S (a :: cs)) : InCut S cs :=
  (feed_app [a] cs).cut S (Cut.mono S g (Nat.le_succ _))

/-- messages 0 to n, newest first -/
def parts (v : Vw K F) : ℕ → List (Vw K F)
  | 0 => [part 0 v]
  | n + 1 => part (n + 1) v :: parts v n

theorem msgs_eq (μ : Mask K F) (cs : List (Coin F)) (h : Ag cs.length (feed cs) c) :
    msgs (prover S P W μ) cs = parts (view S P W c μ) cs.length := by
  induction cs with
  | nil => simp only [msgs, fed, prover, List.length_nil, parts]; rw [Ag.part S P (n := 0) h]
  | cons a cs ih =>
    have := ih fun j hj => ((feed_app [a] cs) j hj).symm.trans (h j (Nat.lt_succ_of_lt hj))
    simp only [msgs, fed, List.length_cons, parts] at this ⊢
    rw [this, prover, Ag.part S P h, List.length_cons]
end NodeHiding
