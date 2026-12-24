import TowerProofs.RegistryFormats
import TowerProofs.KeccakFollows
/-! The Keccak format in the registry: both ends. -/
namespace TowerProofs.SlotProgramsModel.Rgs
open TowerProofs.BlakeCipher hiding words
open TowerProofs.ReferenceVerifier Leaf WeightExact Vk
variable {π : BlakeCipher.Par} {κ : FamilyFormats.Par} {n0 : Nat} {Cert : Type} {b : Build π n0 Cert} {r : Rgs b κ} {x : b.N.X} {ε : ℝ}
/-- the client that serves place J of the statement -/
noncomputable def clK (n0 : ℕ) (k : Vk) (q : ReferenceVerifier.Lv) (l : List ReferenceVerifier.Lv) (p : LvC ⊕ UdC) (s : List LvC) (ce : ℕ → Cert) (T : List (Tab (List TowerField.K))) (o : List TowerField.K × List (List Q) × (ℕ → Q)) (J : ℕ) : Cl Cert :=
  let N := k.core (coin0 n0) dK0 (lv0 (coin0 n0) dK0 k.f q p) (lvs (coin0 n0) dK0 k.f 1 l s); let j := J / 8 + 2 ^ k.f.gg * IndexMaps.brev 3 (J % 8)
  let ln := lnOf ((k.rk (coin0 n0) dK0).In N (N.X T o) j) ((k.rk (coin0 n0) dK0).Out N (N.X T o) j)
  ⟨⟨fun _ _ _ _ => false, fun _ _ => false⟩, 0, ln, pubK (dK0 o.1) J, k.wval ln (pubK (dK0 o.1) J), ce⟩
theorem clK_ok {k : Vk} {q l p s} (h : k.GoodK q l p s) (n : 1024 ≤ n0) (ce : ℕ → Cert) : IOP.Safe (1 / 2 ^ (128 + k.f.X)) (fun T o => ∀ J < 2 ^ (k.f.gg + 3), let c := clK n0 k q l p s ce T o J
    k.P.Sat c.ln c.lp c.val ∧ ∀ t < 64 * k.f.neu, (KeccakPrograms.gate c.ln t).2 = KeccakPerm.f (KeccakPrograms.gate c.ln t).1) (k.VK (coin0 n0) dK0 q l p s) [] :=
  IOP.Safe.mono le_rfl (fun T o _ y J m => by
    have a : J / 8 < 2 ^ k.f.gg := by rw [pow_add] at m; omega
    have c := brev_lt 3 (J % 8)
    have := y.2 (J / 8 + 2 ^ k.f.gg * IndexMaps.brev 3 (J % 8)) (by rw [pow_add]; have := Nat.mul_le_mul_left (2 ^ k.f.gg) (Nat.succ_le_of_lt c); rw [Nat.mul_succ] at this; omega)
    rwa [show k.nat _ = J by rw [Vk.nat, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left, Nat.div_eq_of_lt a, Nat.mod_eq_of_lt a, zero_add, brev_brev (by omega)]; omega] at this)
    (safeK dK0 (by show 4096 ≤ 1 + 4 * n0; omega) h)
theorem stK (k : Vk) (e : k.f.ns = 2 ^ (k.f.gg + 4)) (m) : toD (words dK0 k.f m) = ((List.range (2 ^ (k.f.gg + 3))).map fun J => [(⟨pubK (dK0 m) J 0, pubK (dK0 m) J 1, pubK (dK0 m) J 2, pubK (dK0 m) J 3⟩ : Dg)]).flatten := by
  rw [words, R, e, show 2 ^ (k.f.gg + 4) = 2 * 0 + 2 ^ (k.f.gg + 3) * (2 * 1) by ring, toD_rows]
  refine congrArg List.flatten (List.map_congr_left fun J _ => ?_)
  rw [show 2 * 0 + J * (2 * 1) = 2 * J by omega]; rfl
variable (r x) in
structure ClosedK (ε : ℝ) where
  k : Vk
  q : ReferenceVerifier.Lv
  l : List ReferenceVerifier.Lv
  p : LvC ⊕ UdC
  s : List LvC
  pk : List TowerField.K × List (List Q) × (ℕ → Q) → b.α
  ce : ℕ → Cert
  good : k.GoodK q l p s
  eps : 1 / 2 ^ (128 + k.f.X) ≤ ε
  tree : b.p x = (k.VK (coin0 n0) dK0 q l p s).bind fun o => .ret (pk o)
  st : ∀ o, b.st (pk o) = toD (words dK0 k.f o.1)
  ext : ∀ T o, r.E x T (pk o) = (List.range (2 ^ (k.f.gg + 3))).map (clK n0 k q l p s ce T o)
  kind : b.R.kind x = .r1 ∧ b.R.nc x = 2 ^ (k.f.gg + 3) ∧ r.KP (r.lf x) = k.P ∧ k.P.ncall ≤ 64 * k.f.neu ∧ (r.P x).ct.size = 0
  agree : ∃ vid th ptr V, agree r.VT vid th ptr V (r.ns x) n0 (r.par x).length (r.body x) k.ref = true
  shape : (∀ t nw q v, .opn t nw q v ∈ k.ref → nw % 4 = 0) ∧ ∃ v, .stm 1 v k.f.ns ∈ k.ref
theorem ClosedK.br (c : r.ClosedK x ε) (Z : Zx r.tv) : r.BrAt x := fun B a fn e => by
  obtain ⟨_, _, _, _, g⟩ := c.agree; obtain ⟨w, v, m⟩ := c.shape
  obtain ⟨ρ, y, u, h⟩ := agree_sound (cell_ex fn) Z g e
  obtain ⟨o, k⟩ := runK (C := cx0 n0 r.tv ρ y) c.good
  refine ⟨c.pk (y, o), c.tree ▸ run_ex (cx0_std n0 _ _ _) (k.map _ c.pk) w _ _ _ _ _ h, ?_⟩
  have s := hi_stm _ _ _ _ _ _ h m; have n := hi_len _ _ _ _ _ _ h m
  rw [c.st, ← s]; rw [← s, List.length_take] at n
  exact congrArg _ (List.ext_getElem (by simp [words, R]; omega) fun i _ t => by
    have : i < (toQ y).length := by simp at t; omega
    simp [words, R, dK0, this])
/-- hK: the rows state real Keccak-f calls -/
theorem ClosedK.rbr (c : r.ClosedK x ε) (n : 1024 ≤ n0) (hK : ∀ g, g.1.2 = KeccakPerm.f g.1.1 → r.VK g) : (r.build.p x).Safe ε (fun T a => r.Valid x a (r.E x T a)) [] := by
  show (b.p x).Safe _ _ _
  rw [c.tree]
  refine (IOP.safe_bind _ _ _).mpr (IOP.Safe.mono c.eps (fun T o _ y => ?_) (clK_ok c.good n c.ce))
  show r.Valid x _ _
  obtain ⟨k1, k2, k3, k4, k5⟩ := c.kind
  rw [c.ext]
  refine ⟨⟨⟨0, 0, 0, 0⟩, _, by rw [c.st, stK _ c.good.num.2.2.2.2.1, k1]; rfl, by simp [k2], ?_⟩, fun g m => ?_, fun g m => hK g ?_⟩
  · exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun J m => .inl ⟨k1, rfl, k3 ▸ (y J (List.mem_range.mp m)).1⟩))
  · simp [gates, k5] at m
  · simp only [kg, k1, k3] at m
    obtain ⟨_, m1, m2⟩ := List.mem_flatMap.mp m
    obtain ⟨J, m3, rfl⟩ := List.mem_map.mp m1
    obtain ⟨i, m4, rfl⟩ := List.mem_map.mp m2
    exact (y J (List.mem_range.mp m3)).2 i ((List.mem_range.mp m4).trans_le k4)
#print axioms ClosedK.br
#print axioms ClosedK.rbr
end TowerProofs.SlotProgramsModel.Rgs
