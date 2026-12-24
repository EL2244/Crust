import FlatLedger.LedgerGameJoin
import FlatLedger.ColumnKnowledge
/-! A compiler matched to the general definition of a compiled system: byte carriers for many types, top nodes in place of a root, nodes that name their height, chained digests. An IOP taken as the IOP of the flat design's relation. -/
open Classical TapeTheorems
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace FlatLedger

theorem good_map {Chal Msg Chal' Msg' : Type} (g : Chal' × Msg' → Chal × Msg) (pc : Chal' → Chal) (hg : ∀ e, (g e).1 = pc e.1)
    (B : List (Chal × Msg) → Chal → Prop) : ∀ c, Good (fun c ρ => B (c.map g) (pc ρ)) c → Good B (c.map g)
  | [], _ => trivial
  | e :: c, h => ⟨hg e ▸ h.1, good_map g pc hg B c h.2⟩
/-- Parse messages, columns and challenges from common carriers, test more, and map witnesses: column knowledge carries over. -/
noncomputable def pull {Inst Msg Sym Chal Wit Msg' Sym' Chal' Wit' : Type} [Fintype Chal] [Fintype Chal']
    (I : IOP Inst Msg Sym Chal Wit) (pm : Msg' → Msg) (ps : Sym' → Sym) (pc : Chal' → Chal) (law : ℕ → Law Chal')
    (hl : ∀ i E, (law i).P (fun ρ => E (pc ρ)) = (I.law i).P E) (out : Inst → Wit → Wit') (R : Inst → Wit' → Prop)
    (rows : ∀ X w, I.R X w → R X (out X w)) : IOP Inst Msg' Sym' Chal' Wit' where
  last := I.last
  ℓ := I.ℓ
  law := law
  pos ρ := I.pos (pc ρ)
  pos_ne _ := I.pos_ne _
  pos_sub _ := I.pos_sub _
  V X c ρ f := I.V X (c.map (Prod.map pc pm)) (pc ρ) (ps ∘ f)
  V_local X c ρ f f' h := I.V_local _ _ _ _ _ fun p hp => congrArg ps (h p hp)
  R := R
  ε := I.ε
  ε0 := I.ε0
  B X f c ρ := I.B X (ps ∘ f) (c.map (Prod.map pc pm)) (pc ρ)
  B_small X f c h := by
    have := I.B_small X (ps ∘ f) (c.map (Prod.map pc pm)) (by simpa using h)
    rw [List.length_map] at this
    exact (hl _ _).trans_le this
  Dec X c g := out X (I.Dec X (c.map (Prod.map pc pm)) fun p => (g p).map ps)
  CK X f c h g A hA d := by
    have := I.CK X (ps ∘ f) (c.map (Prod.map pc pm)) (by simpa using h) (good_map _ pc (fun _ => rfl) _ c g) A hA
      (d.trans_eq (hl _ fun ρ => I.pos ρ ⊆ A ∧ I.V X (c.map (Prod.map pc pm)) ρ (ps ∘ f)))
    refine rows _ _ ?_
    convert this using 3 with p
    by_cases hp : p ∈ A <;> simp [hp]

/-- A node with its height, or a formal pair above the top nodes. -/
inductive HX (W : Type) where
  | low (w : W) (ht : ℕ)
  | top (a b : HX W)

/-- The compiler on the one function h. Paths have lo nodes, below 2^hi top nodes. The key of the first
digest is part of its nonce. -/
structure Comp (W : Type) where
  (Ty Stmt Port Msg Sym Chal Wit Nonce Salt Str Dig : Type)
  [finTy : Fintype Ty] [finChal : Fintype Chal] [inhSym : Inhabited Sym] [inhStr : Inhabited Str]
  iop : Ty → IOP (Stmt × Port) Msg Sym Chal Wit
  h : Str → W
  col : Salt × Sym → Str
  col_inj : Function.Injective col
  nd : ℕ → W × W → Str
  nd_inj : ∀ i, Function.Injective (nd i)
  (lo hi : ℕ)
  dig : (Port × HX W × Nonce) ⊕ (W × Msg × Nonce) → Str
  dig_inj : Function.Injective dig
  cut : Ty → ℕ → W → Dig
  b : Ty → ℕ → ℕ
attribute [instance] Comp.finTy Comp.finChal Comp.inhSym Comp.inhStr

namespace Comp
variable {W : Type} (C : Comp W)
def hX : (C.Salt × C.Sym) ⊕ (HX W × HX W) → HX W
  | .inl z => .low (C.h (C.col z)) 0
  | .inr (.low a i, .low b j) => if i = j ∧ i < C.lo then .low (C.h (C.nd (i + 1) (a, b))) (i + 1) else .top (.low a i) (.low b j)
  | .inr (a, b) => .top a b
def real : (C.Salt × C.Sym) ⊕ (HX W × HX W) → C.Str
  | .inl z => C.col z
  | .inr (.low a i, .low b _) => C.nd (i + 1) (a, b)
  | .inr _ => default
def lastIn : Tau C.Port (HX W) C.Nonce C.Msg → C.Str
  | .first y rt ν => C.dig (.inl (y, rt, ν))
  | .next τ m ν => C.dig (.inr (C.h (lastIn τ), m, ν))
def allIn : Tau C.Port (HX W) C.Nonce C.Msg → List C.Str
  | .first y rt ν => [C.dig (.inl (y, rt, ν))]
  | .next τ m ν => C.lastIn (.next τ m ν) :: allIn τ
noncomputable def sys : Sys where
  Ty := C.Ty
  Stmt := C.Stmt
  Port := C.Port
  Msg := C.Msg
  Sym := C.Sym
  Chal := C.Chal
  Wit := C.Wit
  Nonce := C.Nonce
  Salt := C.Salt
  Str := (C.Salt × C.Sym) ⊕ (HX W × HX W)
  Hash := HX W
  Dig := C.Dig
  Link := Fin (2 ^ 256)
  neLink := ⟨⟨0, by positivity⟩⟩
  iop := C.iop
  h := C.hX
  leaf := .inl
  leaf_inj := Sum.inl_injective
  node := .inr
  node_inj := Sum.inr_injective
  depth _ := C.lo + C.hi
  D ty i τ := C.cut ty i (C.h (C.lastIn τ))
  b := C.b
  K _ _ := 1
  lab _ := none

/-- A collision in the formal tree is a collision of h. -/
theorem emb_ok (x : C.sys.Str × C.sys.Str) (h : Coll C.sys.h x) : Coll C.h (C.real x.1, C.real x.2) := by
  obtain ⟨x, y⟩ := x
  obtain ⟨ne, e⟩ := h
  change C.hX x = C.hX y at e
  change x ≠ y at ne
  rcases x with x | ⟨⟨a, i⟩ | _, ⟨b, j⟩ | _⟩ <;> rcases y with y | ⟨⟨a', i'⟩ | _, ⟨b', j'⟩ | _⟩ <;> simp only [hX] at e
  case inl.inl => exact ⟨fun z => ne (congrArg _ (C.col_inj z)), (HX.low.inj e).1⟩
  case inr.low.low.inr.low.low =>
    split_ifs at e with c c' c'
    · obtain ⟨e1, e2⟩ := HX.low.inj e
      obtain rfl : i = i' := by omega
      obtain ⟨rfl, -⟩ := c
      obtain ⟨rfl, -⟩ := c'
      exact ⟨fun z => ne (by cases C.nd_inj _ z; rfl), e1⟩
    · cases e; exact absurd rfl ne
  all_goals first
    | (cases e; exact absurd rfl ne)
    | cases e
    | (split_ifs at e <;> simp at e)
theorem chained (τ) : ∀ τ', τ ≠ τ' → C.lastIn τ = C.lastIn τ' → ∃ a ∈ C.allIn τ, ∃ b ∈ C.allIn τ', Coll C.h (a, b) := by
  have m : ∀ τ, C.lastIn τ ∈ C.allIn τ := fun τ => by cases τ <;> exact List.mem_cons_self
  induction τ with
  | first y rt ν => intro τ' ne e; cases τ' <;> cases C.dig_inj e; exact absurd rfl ne
  | next τ a ν ih =>
    intro τ' ne e
    cases τ' with
    | first => cases C.dig_inj e
    | next τ' a' ν' =>
      obtain ⟨e1, ⟨⟩⟩ := Prod.mk.inj (Sum.inr.inj (C.dig_inj e))
      by_cases c : C.lastIn τ = C.lastIn τ'
      · obtain ⟨x, hx, y, hy, r⟩ := ih τ' (fun e => ne (e ▸ rfl)) c
        exact ⟨x, List.mem_cons_of_mem _ hx, y, List.mem_cons_of_mem _ hy, r⟩
      · exact ⟨_, List.mem_cons_of_mem _ (m τ), _, List.mem_cons_of_mem _ (m τ'), c, e1⟩
/-- What finder F_i holds is a collision of h cut to digest i. -/
theorem solves (ty i) (U : Finset C.sys.Val) (nl : ∀ u ∈ U, u.2 = none) (h : C.sys.Solves ty i U) :
    ∃ u ∈ U, ∃ u' ∈ U, ∃ a ∈ C.allIn u.1, ∃ b ∈ C.allIn u'.1, Coll (fun s => C.cut ty i (C.h s)) (a, b) := by
  have m : ∀ τ, C.lastIn τ ∈ C.allIn τ := fun τ => by cases τ <;> exact List.mem_cons_self
  rcases h with ⟨h1, d, h2⟩ | ⟨u, hu, _, _, _, _, e, _⟩
  · obtain ⟨a, ha, b, hb, ne⟩ := Finset.one_lt_card.mp h1
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    refine ⟨u, hu, v, hv, ?_⟩
    by_cases c : C.lastIn u.1 = C.lastIn v.1
    · obtain ⟨x, hx, y, hy, r⟩ := C.chained _ _ ne c
      exact ⟨x, hx, y, hy, r.1, congrArg (C.cut ty i) r.2⟩
    · exact ⟨_, m _, _, m _, c, (h2 u hu).trans (h2 v hv).symm⟩
  · cases (nl u hu).symm.trans e

/-- Finder F_i ends with two distinct inputs of h, among those it holds, that agree under the cut of digest i. -/
def FColl (M : MainLine C.sys) (ty : C.Ty) (i : ℕ) (H : M.Run) (tp : M.Tapes) : Prop :=
  ∃ π ∈ M.Out H, π.id = ty ∧ ∃ U, M.Fil i H tp π = .fail U ∧ ∃ u ∈ insert (π.val i) U, ∃ u' ∈ insert (π.val i) U,
    ∃ a ∈ C.allIn u.1 ++ (u.2.map C.real).toList, ∃ b ∈ C.allIn u'.1 ++ (u'.2.map C.real).toList,
      Coll (fun s => C.cut ty i (C.h s)) (a, b)
theorem fwin_eq (M : MainLine C.sys) (ty i) (hi : i ≤ (C.iop ty).last) : M.FWin ty i = C.FColl M ty i := by
  funext H tp
  refine propext ⟨?_, fun ⟨π, a, b, U, c, _⟩ => ⟨π, a, b, U, c⟩⟩
  rintro ⟨π, hπ, rfl, U, hU⟩
  refine ⟨π, hπ, rfl, U, hU, ?_⟩
  have m : ∀ τ, C.lastIn τ ∈ C.allIn τ := fun τ => by cases τ <;> exact List.mem_cons_self
  rcases M.fail_solves hπ hi hU with ⟨h1, d, h2⟩ | ⟨u, hu, v, hv, a, b, e, e', c⟩
  · obtain ⟨a, ha, b, hb, ne⟩ := Finset.one_lt_card.mp h1
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    refine ⟨u, hu, v, hv, ?_⟩
    by_cases c : C.lastIn u.1 = C.lastIn v.1
    · obtain ⟨x, hx, y, hy, r⟩ := C.chained _ _ ne c
      exact ⟨x, List.mem_append_left _ hx, y, List.mem_append_left _ hy, r.1, congrArg (C.cut π.id i) r.2⟩
    · exact ⟨_, List.mem_append_left _ (m _), _, List.mem_append_left _ (m _), c, (h2 u hu).trans (h2 v hv).symm⟩
  · have r := C.emb_ok _ c
    exact ⟨u, hu, v, hv, C.real a, List.mem_append_right _ (by rw [e]; exact List.mem_singleton_self _), C.real b,
      List.mem_append_right _ (by rw [e']; exact List.mem_singleton_self _), r.1, congrArg (C.cut π.id i) r.2⟩

/-- The climb that Check runs, the formal tree over the top nodes, and the path in it. -/
def rclimb : ℕ → W → ℕ → List W → W
  | _, x, _, [] => x
  | i, x, p, y :: ys => rclimb (i + 1) (C.h (C.nd (i + 1) (kids p x y))) (p / 2) ys
def form (tops : ℕ → W) : ℕ → ℕ → HX W
  | 0, q => .low (tops q) C.lo
  | k+1, q => .top (form tops k (2 * q)) (form tops k (2 * q + 1))
def lift : ℕ → List W → List (HX W)
  | _, [] => []
  | i, y :: ys => .low y i :: lift (i + 1) ys
def upper (tops : ℕ → W) : ℕ → ℕ → ℕ → List (HX W)
  | _, 0, _ => []
  | d, k+1, q => C.form tops d (if q % 2 = 0 then q + 1 else q - 1) :: upper tops (d + 1) k (q / 2)
theorem hX_form (tops d a b) : C.hX (.inr (C.form tops d a, C.form tops d b)) = .top (C.form tops d a) (C.form tops d b) := by
  cases d <;> simp [form, hX]
theorem climb_upper (tops k) : ∀ d q, (C.upper tops d k q).length = k ∧
    climb C.hX .inr (C.form tops d q) q (C.upper tops d k q) = C.form tops (d + k) (q / 2 ^ k) := by
  induction k with
  | zero => intro d q; simp [upper, climb]
  | succ k ih =>
    intro d q
    have : C.hX (.inr (kids q (C.form tops d q) (C.form tops d (if q % 2 = 0 then q + 1 else q - 1)))) =
        C.form tops (d + 1) (q / 2) := by
      unfold kids; split_ifs with c
      · rw [hX_form, form, show 2 * (q / 2) = q by omega]
      · rw [hX_form, form, show 2 * (q / 2) = q - 1 by omega, show q - 1 + 1 = q by omega]
    simp only [upper, climb, this, ih, List.length_cons, true_and]
    rw [Nat.div_div_eq_div_mul, ← pow_succ', show d + 1 + k = d + (k + 1) by omega]
theorem climb_lift (zs) (ys : List W) : ∀ i x p, i + ys.length ≤ C.lo → (lift i ys).length = ys.length ∧
    climb C.hX .inr (.low x i) p (lift i ys ++ zs) =
      climb C.hX .inr (.low (C.rclimb i x p ys) (i + ys.length)) (p / 2 ^ ys.length) zs := by
  induction ys with
  | nil => intro i x p _; simp [lift, rclimb]
  | cons y ys ih =>
    intro i x p h
    simp only [List.length_cons] at h
    have : C.hX (.inr (kids p (.low x i) (.low y i))) = .low (C.h (C.nd (i + 1) (kids p x y))) (i + 1) := by
      unfold kids; split_ifs <;> simp [hX, show i < C.lo by omega]
    obtain ⟨a, b⟩ := ih (i + 1) (C.h (C.nd (i + 1) (kids p x y))) (p / 2) (by omega)
    simp only [lift, List.cons_append, climb, this, rclimb, a, b, List.length_cons, true_and]
    rw [Nat.div_div_eq_div_mul, ← pow_succ', show i + 1 + ys.length = i + (ys.length + 1) by omega]
/-- A path of lo nodes to top node p / 2^lo is a path to the formal root in the general definition. -/
theorem path_ok (tops : ℕ → W) (z : C.Salt × C.Sym) (p : ℕ) (hp : p < 2 ^ (C.lo + C.hi)) (ys : List W) (len : ys.length = C.lo)
    (h : C.rclimb 0 (C.h (C.col z)) p ys = tops (p / 2 ^ C.lo)) :
    (lift 0 ys ++ C.upper tops 0 C.hi (p / 2 ^ C.lo)).length = C.lo + C.hi ∧
    climb C.sys.h C.sys.node (C.sys.h (C.sys.leaf z)) p (lift 0 ys ++ C.upper tops 0 C.hi (p / 2 ^ C.lo)) =
      C.form tops C.hi 0 := by
  obtain ⟨a, b⟩ := C.climb_lift (C.upper tops 0 C.hi (p / 2 ^ C.lo)) ys 0 (C.h (C.col z)) p (by omega)
  obtain ⟨c, d⟩ := C.climb_upper tops C.hi 0 (p / 2 ^ C.lo)
  refine ⟨by rw [List.length_append, a, c, len], b.trans ?_⟩
  rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.div_eq_of_lt hp, zero_add] at d
  rw [h, len, zero_add]; exact d
end Comp
end FlatLedger
