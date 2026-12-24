import AesEmRelation
/-! The AES-EM instance of Par and Rel, with Z as in the line signature. -/
open Finset
namespace AesLineSignature
open Line Line.Par
set_option linter.unusedSectionVars false
variable {E L : Type} [Field E] [AddCommGroup L] [Algebra B E] [CharP E 2]
  (be : Fin 16 → E) (hbe : LinearIndependent B be)
local notation "ι" => algebraMap B E

def pk (c : St) : E := ∑ p, be p * ι (c p)
/-- the 24 non-mu word pairs in leaf order: t0 s1 t1 s2 | t2 s3 t3 s4 u0 | ... | t8 s9 t9 s0 u3 -/
def ord : Fin 24 → (Bool × Fin 10) ⊕ Fin 4 :=
  ![.inl (true,0), .inl (false,1), .inl (true,1), .inl (false,2),
    .inl (true,2), .inl (false,3), .inl (true,3), .inl (false,4), .inr 0,
    .inl (true,4), .inl (false,5), .inl (true,5), .inl (false,6), .inr 1,
    .inl (true,6), .inl (false,7), .inl (true,7), .inl (false,8), .inr 2,
    .inl (true,8), .inl (false,9), .inl (true,9), .inl (false,0), .inr 3]
def Ymap : ((I → B) × (Fin 4 → E)) →ₗ[B] (Fin 24 → E) where
  toFun v k := (ord k).elim (fun a => pk be fun p => v.1 (a.1, a.2, p)) v.2
  map_add' v w := by
    funext k; simp only [Pi.add_apply]; cases ord k <;> simp [pk, mul_add, sum_add_distrib]
  map_smul' c v := by
    funext k; simp only [Pi.smul_apply]
    cases ord k
    · simp only [pk, Sum.elim_inl, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply]
      rw [Algebra.smul_def, mul_sum]; exact sum_congr rfl fun _ _ => by ring
    · rfl

variable (G' : L → (E × E →+ L)) (hG' : ∀ w ≠ 0, ∀ γ γ', G' γ w = 0 → G' γ' w = 0 → γ = γ')
/-- constraint (false,r): linear rows, power al^r; (true,r): products, al^(10+r) -/
def par : Par B E L I (Fin 4) (Bool × Fin 10) (Fin 15) where
  b e := be e.castSucc
  hb := hbe.comp _ (Fin.castSucc_injective _)
  n := 24
  Y := Ymap be
  hY := (injective_iff_map_eq_zero _).2 fun v h => by
    have s : ∀ a, ∃ k, ord k = a := by decide
    have h' : ∀ a : (Bool × Fin 10) ⊕ Fin 4, a.elim (fun a => pk be fun p => v.1 (a.1, a.2, p)) v.2 = 0 :=
      fun a => by obtain ⟨k, rfl⟩ := s a; exact congrFun h k
    exact Prod.ext (funext fun j => (pack_zero be hbe fun p => v.1 (j.1, j.2.1, p)).1 (h' (.inl (j.1, j.2.1))) j.2.2)
      (funext fun m => h' (.inr m))
  G' := G'
  hG' := hG'
  d := 16
  J := {1, 2, 4, 8, 16}
  hJ := by decide
  hd := by decide
  lo m := 2 ^ m.1
  tw m := m.1
  hlo := by decide
  hhi := by decide
  s := 20
  ex k := if k.1 then 10 + k.2 else k.2
  hex := by decide
  hs := by decide
theorem par_up : (par be hbe G' hG').Up :=
  ⟨(by decide : Function.Injective fun m : Fin 4 => 2 ^ m.1),
   (by decide : ∀ j ∈ ({1, 2, 4, 8, 16} : Finset ℕ), j ≠ 16 → ∃ m : Fin 4, 2 ^ m.1 = j)⟩

/-- the linear form giving byte p of the S-box input row a^r: s^(r+1) under the inverse of the AES column-mixing layer, or s^0 for r = 9 -/
def qa (r : Fin 10) (p : Fin 16) : (I → E) →ₗ[E] E :=
  if r = 9 then .proj (false, 0, p) else ∑ d, ι (IM d) • .proj (false, r + 1, rot p d)
def zz (kap : Fin 10 → E) (k : Bool × Fin 10) (q : I → E) (D : E) : E :=
  if k.1 then D ^ 14 * ∑ p, be p * (q (false, k.2, p) * q (true, k.2, p) + D ^ 2)
  else kap k.2 * D ^ 16 + ∑ i : Fin 5, D ^ (16 - 2 ^ i.1) *
    ∑ p, be p * (ι (Nc i) * qa k.2 p q ^ 2 ^ i.1 + ι (Mc i) * q (true, k.2, SR p) ^ 2 ^ i.1)

def rel (kap : Fin 10 → E) : Rel (par be hbe G' hG') where
  z := zz be kap
  c k q := zz be kap k q 1
  hom := by
    have h0 := hom_mon (E := E) (I := I) [] {1, 2, 4, 8, 16} 16 (by simp [Mon.deg]) (by simp [sums])
    have h1 := fun (l : (I → E) →ₗ[E] E) (i : Fin 5) => hom_mon [(l, i.1)] {1, 2, 4, 8, 16} 16
      (by simp only [Mon.deg, List.map, List.sum_cons]; revert i; decide)
      (by simp only [List.map]; revert i; decide)
    have h2 := fun (l l' : (I → E) →ₗ[E] E) => hom_mon [(l, 0), (l', 0)] {1, 2, 4, 8, 16} 16
      (by simp [Mon.deg]) (by simp only [List.map]; decide)
    rintro ⟨_ | _, r⟩
    · convert (h0.mul (kap r)).add (IsHom.sum univ _ _ fun (i : Fin 5) _ => IsHom.sum univ _ _ fun p _ =>
        (((h1 (qa r p) i).mul (ι (Nc i))).add
          ((h1 (.proj (true, r, SR p)) i).mul (ι (Mc i)))).mul (be p)) using 1
      · rfl
      · rfl
      · funext q D
        simp only [zz, Mon.ev, Mon.deg, mul_sum]
        simp only [List.map, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, add_zero, mul_one,
          one_mul, Nat.sub_zero, Bool.false_eq_true, if_false, LinearMap.proj_apply]
        congr 1; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      · funext q; simp [zz, Mon.ev]
    · convert IsHom.sum univ _ _ fun p _ =>
        ((h2 (.proj (false, r, p)) (.proj (true, r, p))).add h0).mul (be p) using 1
      · rfl
      · rfl
      · funext q D
        simp [zz, Mon.ev, Mon.deg, mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      · funext q; simp [zz, Mon.ev]

/-- the 20 packed constraints hold iff the 320 byte constraints hold -/
theorem valid_iff (k : Fin 10 → St) (W : I → B) :
    Valid (rel be hbe G' hG' fun r => pk be fun p => lin Nc (k r p)) W ↔ ByteOK k W := by
  have a : ∀ r p, qa r p (emb W) = ι (aB W r p) := fun r p => by
    unfold qa aB; split_ifs
    · rfl
    · simp [emb, mix]; simp only [Algebra.smul_def]
  have e1 : ∀ kap r, zz be kap (true, r) (emb W) 1 =
      ∑ p, be p * ι (W (false, r, p) * W (true, r, p) + 1) := by simp [zz, emb]
  have e2 : ∀ r, zz be (fun r => pk be fun p => lin Nc (k r p)) (false, r) (emb W) 1 = ∑ p, be p *
      ι (lin Nc (aB W r p) + lin Mc (W (true, r, SR p)) + lin Nc (k r p)) := fun r => by
    simp only [zz, a, Bool.false_eq_true, if_false, one_pow, one_mul, mul_one, pk]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [map_add, mul_add, add_comm, ← mul_sum]; simp [emb, lin, sum_add_distrib]
  simp only [Valid, rel, Prod.forall, Bool.forall_bool, e1, e2, pack_zero be hbe, CharTwo.add_eq_zero,
    ByteOK, forall_and]
  exact and_comm

/-- a valid witness for kappa(rk,y) is exactly the trace of a zero-free x with AES_rk(x)+x = y -/
theorem valid_aes (rk y W) :
    Valid (rel be hbe G' hG' fun r => pk be fun p => lin Nc (kOf rk y r p)) W ↔
      ∃ x, aes rk x + x = y ∧ ∀ (r : Fin 10) p, W (false, r, p) = sin rk x r p ∧ W (false, r, p) ≠ 0 ∧
        W (true, r, p) = (W (false, r, p))⁻¹ := (valid_iff ..).trans (byteOK_iff ..)

/-- the inverse S-box -/
def sbInv (a : B) : B := let b := a + β 0x63; (rotl b 1 + rotl b 3 + rotl b 6)⁻¹
/-- the plaintext from the state s^1, by undoing one round -/
def unround (rk : ℕ → St) (s : St) : St := fun p => sbInv (mix IM (s + rk 1) (13 * p)) + rk 0 p
theorem unround_sin (rk x) : unround rk (sin rk x 1) = x := funext fun p => by
  rw [unround, sin, (st_add_iff _ _ _).2 rfl, (mix_iff _ _).2 rfl, sub,
    (by decide +kernel : ∀ a, sbInv (sb a) = a), (by decide : ∀ p, SR (13 * p) = p), sin, Pi.add_apply, add_assoc,
    CharTwo.add_self_eq_zero, add_zero]
#print axioms par_up
#print axioms valid_aes
#print axioms unround_sin
end AesLineSignature
