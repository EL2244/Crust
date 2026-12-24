import Seal.Join
import Seal.GroundBits
/-! The bits of the mixing, depth, site and layer steps and the switch: mixing X + 5, cross X + 2, eq, sum and the depth closings X + 1,
stage closings and switch X. -/
open Finset Module
open scoped Classical NNReal
namespace Seal
open PolyMultLevels BlockRowFolds
variable {F O O' : Type} [Field F] [Fintype F] {lam X : ℕ}
variable (lam) in
def GrV (π : F → Proto (O × F)) (bs : List ℕ) : Prop := ∀ v, Gr lam (π v) bs
theorem GrV.seq {π : F → Proto (O × F)} {f : O → F → Proto (O' × F)} {a b} (h : GrV lam π a) (k : ∀ o, GrV lam (f o) b) :
    GrV lam (seq π f) (a ++ b) := fun v => Gr.bind (fun o : O × F => k o.1 o.2) (h v)
theorem gr_ret (o : O) (g : F → F) : GrV lam (ret o g) [] := fun _ => rfl
theorem GrV.ret {π : F → Proto (O × F)} {a} (h : GrV lam π a) (f : O → O') (g : O → F → F) :
    GrV lam (Seal.seq π fun o => ret (f o) (g o)) a := List.append_nil a ▸ h.seq fun _ => gr_ret _ _
theorem gr_rounds {b} : ∀ n (π : Fin n → F → Proto (F × F)), (∀ i, GrV lam (π i) [b]) → GrV lam (rounds n π) (List.replicate n b)
  | 0, _, _ => gr_ret _ _
  | n + 1, _, h => (h 0).seq fun _ => (gr_rounds n _ fun i => h i.succ).ret _ _
variable (h1 : (1 / Fintype.card F : ℝ≥0) ≤ 2 ^ X / 2 ^ lam)
include h1
theorem deg_le {d j : ℕ} (h : d ≤ 2 ^ j) : (d / Fintype.card F : ℝ≥0) ≤ 2 ^ (X + j) / 2 ^ lam := by
  rw [pow_add, mul_comm, mul_div_assoc, div_eq_mul_one_div]
  gcongr
  exact_mod_cast h
theorem gr_quad {d j mk} {κ : F → F} (h : d ≤ 2 ^ j) : GrV lam (quad d mk κ) [X + j] := fun _ _ => ⟨_, _, rfl, deg_le h1 h, fun _ => rfl⟩
theorem gr_eqs {n} (r : Fin n → F) : GrV lam (rounds n fun i => eq1 (r i)) (List.replicate n (X + 1)) :=
  gr_rounds _ _ fun _ => gr_quad h1 (d := 2) (by norm_num)
theorem gr_sums (n) : GrV lam (rounds n fun _ => (sum1 : F → _)) (List.replicate n (X + 1)) :=
  gr_rounds _ _ fun _ => gr_quad h1 (d := 2) (by norm_num)
theorem gr_closing (e j) : GrV lam (closing (F := F) e) [X + j] := fun _ _ =>
  ⟨_, _, rfl, by simpa using deg_le h1 (d := 1) (j := j) Nat.one_le_two_pow, fun _ => rfl⟩
theorem gr_cross : ∀ k n (p : F), GrV lam (cross k n p) (List.replicate k (X + 2) ++ [X + 1])
  | 0, _, _ => (gr_closing h1 _ 1).ret _ _
  | k + 1, _, _ => (gr_quad h1 (by norm_num)).seq fun _ => (gr_cross k _ _).ret _ _
section
variable {U M : Type} [Fintype U] {W : U → Type} [∀ u, AddCommGroup (W u)] [∀ u, Module F (W u)] [AddCommGroup M] [Module F M]
  {n : U → ℕ} (live : ∀ u, Cube (n u) → Prop) (us : List U)
theorem gr_eqAll (has : U → Prop) (r : Pts F n) : ∀ l : List U,
    GrV lam (eqAll has l r) (l.flatMap fun u => if has u then List.replicate (n u) (X + 1) else [])
  | [] => gr_ret _ _
  | u :: l => GrV.seq (by dsimp only; split_ifs; exacts [gr_eqs h1 _, gr_ret _ _]) fun _ => (gr_eqAll has r l).ret _ _
omit h1 in
noncomputable def Depth.bits (X : ℕ) (n : U → ℕ) (D : Depth F W) : List ℕ :=
  (us.flatMap fun u => if Nonempty (D.Cv u) then List.replicate (n u) (X + 1) else []) ++
    if Nonempty (Σ u, D.Cv u) then List.replicate D.kc (X + 2) ++ [X + 1] else []
theorem gr_depths : ∀ (l : List (Depth F W)) s, GrV lam (depths live us l s) (l.flatMap (Depth.bits us X n))
  | [], _ => gr_ret _ _
  | D :: l, _ => GrV.seq ((gr_ret _ _).seq fun _ => (gr_eqAll h1 _ _ us).seq fun _ =>
      GrV.ret (by split_ifs; exacts [gr_cross h1 _ _ _, gr_ret _ _]) _ _) (gr_depths l)
variable {M' : Type} [AddCommGroup M'] [Module F M'] {j e l : ℕ}
theorem gr_stage (L : Layer F M' M j e) (s : (Fin l → F) × Dual F M) :
    GrV lam (L.stage s) (List.replicate l (X + 1) ++ (List.replicate j (X + 1) ++ [X])) :=
  (gr_ret _ _).seq fun _ => (gr_eqs h1 _).seq fun _ => (gr_sums h1 _).seq fun _ => (gr_closing h1 _ 0).ret _ _
theorem gr_tower (LA : ℕ → Layer F M' M j e) (LB : ℕ → Layer F M M' j e) : ∀ d (s : (Fin l → F) × Dual F M), GrV lam (tower LA LB d s)
    (List.replicate (2 * d) (List.replicate l (X + 1) ++ (List.replicate j (X + 1) ++ [X]))).flatten
  | 0, _ => gr_ret _ _
  | d + 1, _ => (gr_stage h1 _ _).seq fun _ => (gr_stage h1 _ _).seq (gr_tower LA LB d)
end
variable {F' St Y J : Type} [Algebra F2 F] [Field F'] [Fintype F'] [Algebra F2 F'] [Fintype St] [Fintype Y] [Fintype J] {l : ℕ}
  (T : Plan F F' St l)
omit h1 in
/-- bd: the bits of the depth step, which the shape fixes. -/
def Plan.bits (X m : ℕ) (bd : List ℕ) : List ℕ := (X + 5) :: (bd ++ (List.replicate l (X + 1) ++
  (List.replicate (2 * T.nd) (List.replicate l (X + 1) ++ (List.replicate T.j (X + 1) ++ [X]))).flatten)) ++ List.replicate m X
theorem gr_front (hD : T.D ≤ 32) {bd} (hb : ∀ c, (T.prog c).ds.flatMap (Depth.bits (T.prog c).us X (T.prog c).n) = bd) (m)
    (es : J → F) (loc : Cube l × St → Option (Y × J)) : Gr lam (T.front m es loc) (T.bits X m bd) := by
  have h2 : (1 / Fintype.card F' : ℝ≥0) ≤ 2 ^ X / 2 ^ lam := Fintype.card_congr T.ι.toEquiv ▸ h1
  refine Gr.bind (fun _ => (gr_switch h1 _ _ _ _).map _) (p := T.steps) ⟨_, _, rfl, deg_le h1 (j := 5) hD, fun c => ?_⟩
  rw [← hb c]
  refine GrV.seq (gr_depths h1 _ _ _ _) (fun s => GrV.seq (π := sites _ _ _ s) ?_ fun s v => ?_) 0
  · exact (gr_ret _ _).seq fun _ => (gr_sums h1 _).ret _ _
  · exact (gr_tower h2 T.LA T.LB T.nd _ _).map _
end Seal
