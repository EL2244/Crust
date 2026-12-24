import TowerProofs.RegistryBuild
/-! The model's parameters, constructed: sorts of counters, squeeze keys, table of formats, names of digests, fingerprint field. -/
set_option linter.deprecated false
set_option maxRecDepth 20000
namespace TowerProofs.SlotProgramsModel.ModelParams
open TowerProofs.BlakeCipher Classical
def gs (t : TowerField.K) : Srt := let n := t.toNat; if n % 256 = 1 ∨ n % 256 = 2 then .abs else if n % 256 = 3 then .bun else if n % 256 = 4 then .col (n / 256 % 256 = 0) else if n % 256 = 5 then .node else
  if n % 256 = 6 then .dig (n / 65536 % 65536) else .junk
def sqc (t : TowerField.K) : Option TowerField.K := if t.toNat % 256 = 2 ∧ 2 ^ 16 ≤ t.toNat ∧ t.toNat < 2 ^ 48 then some (.ofNat 64 (t.toNat / 65536 * 65536 + 3)) else none
def kk (rd j : Nat) : Q := Q.of (min rd 4095 * 2 ^ 64 + j * 2 ^ 96)
theorem d2_inj {a b c d} (h : d2 a b = d2 c d) : a = c ∧ b = d := by
  have := (φD_dg a b).symm.trans ((congrArg (fun x => φD (cvD x)) h).trans (φD_dg c d)); exact ⟨congrArg (·.re) this, congrArg (·.im) this⟩
theorem of_inj {a b} (x : a < 2 ^ 128) (y : b < 2 ^ 128) (h : Q.of a = Q.of b) : a = b := by
  have := congrArg BitVec.toNat h; rwa [Q.of, Q.of, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt x, Nat.mod_eq_of_lt y] at this
@[reducible] noncomputable def par {n : Nat} (fd : Fin (n + 1) → Q × Q) (h : Function.Injective fun i => (fd i).1) : BlakeCipher.Par where
  J := n * 2 ^ 22 + (2 ^ 22 - 1)
  gs := gs
  sqc := sqc
  sqc_ok t t' e := by
    obtain ⟨c, e⟩ := Option.ite_none_right_eq_some.1 e; cases e
    have : (BitVec.ofNat 64 (t.toNat / 65536 * 65536 + 3)).toNat = t.toNat / 65536 * 65536 + 3 := by rw [BitVec.toNat_ofNat]; omega
    exact ⟨if_pos (.inr c.1), by rw [gs, this, if_neg (by omega), if_pos (by omega)], by omega, by omega⟩
  key i := d2 (fd (Fin.ofNat _ (i / 2 ^ 22))).1 ((fd (Fin.ofNat _ (i / 2 ^ 22))).2 + kk (i / 1024 % 4096) (i % 1024))
  key_inj i j e := by
    obtain ⟨a, b⟩ := d2_inj e; have c := h a; rw [c] at b
    have d := of_inj (by omega) (by omega) (add_left_cancel b); have u : i.1 / 2 ^ 22 % (n + 1) = j.1 / 2 ^ 22 % (n + 1) := congrArg Fin.val c; have := i.2; have := j.2
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at u; ext; omega
  C0 := Finset.univ.image (fun i => d2 (fd i).1 (fd i).2) ∪ (Finset.range 65537).image ivD
variable {n : Nat} (fd : Fin (n + 1) → Q × Q) (h : Function.Injective fun i => (fd i).1)
theorem ctr_nat {r k s} (a : r < 65536) (b : k < 256) (c : s < 256) : (ctr r k s).toNat = k + 256 * s + 65536 * r + 0x7170 * 2 ^ 32 := by rw [ctr, BitVec.toNat_ofNat]; omega
theorem srt_ctr {r k s} (a : r < 65536) (b : k < 256) (c : s < 256) : srt (par fd h) (ctD (ctr r k s)) = gs (ctr r k s) := by
  have := ctr_nat a b c; generalize ctr r k s = t at this ⊢; rw [srt]; exact if_pos ⟨⟨rfl, rfl, by show t.toNat < _; omega, by show LF.toNat < _; decide⟩, by show _ ≤ t.toNat; omega, rfl⟩
theorem std {r} (a : r < 65536) : Std (par fd h) r := by
  have t := fun b : Bool => Nat.lt_of_le_of_lt b.toNat_le (show 1 < 256 by omega)
  refine ⟨fun b => ⟨?_, ?_⟩, fun b => ⟨?_, ?_⟩, fun s c => ?_, ?_, ?_⟩
  · rw [srt_ctr _ _ a (by omega) (t b), gs, ctr_nat a (by omega) (t b), if_pos (by omega)]
  · simp only []; rw [sqc, ctr_nat a (by omega) (t b), if_neg (by omega)]
  · rw [srt_ctr _ _ a (by omega) (t b), gs, ctr_nat a (by omega) (t b), if_pos (by omega)]
  · have := t b; simp only []; rw [sqc, ctr_nat a (by omega) (t b), if_pos (by omega), ctr, show (2 + 256 * b.toNat + 65536 * r + 0x7170 * 2 ^ 32) / 65536 * 65536 + 3 = 3 + 256 * 0 + 65536 * r + 0x7170 * 2 ^ 32 by omega]
  · rw [srt_ctr _ _ a (by omega) c, gs, ctr_nat a (by omega) c, if_neg (by omega), if_neg (by omega), if_pos (by omega)]; congr 1; exact decide_eq_decide.2 (by omega)
  · rw [srt_ctr _ _ a (by omega) (by omega), gs, ctr_nat a (by omega) (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  · rw [srt_ctr _ _ a (by omega) (by omega), gs, ctr_nat a (by omega) (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; congr 1; omega
variable {X : Type} (ix : X → Fin (n + 1)) (hx : Function.Injective ix) (ro : X → Nat → List Nat) (tbl : X → Nat → Nat ⊕ Nat)
@[reducible] noncomputable def nf : NF (par fd h) 1024 where
  X := X
  fd x := d2 (fd (ix x)).1 (fd (ix x)).2
  fd_inj _ _ e := hx (h (d2_inj e).1)
  fd_mem _ := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  ro := ro
  tbl := tbl
  kx x rd j := ⟨ix x * 2 ^ 22 + min rd 4095 * 1024 + j, by have := (ix x).2; have := j.2; show _ < n * 2 ^ 22 + (2 ^ 22 - 1) + 1; omega⟩
  kx_inj _ _ _ _ e := Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
  tk x := keyP (fd (ix x))
  tg _ rd z := isKB (par fd h) z ∧ rdOf z = rd
theorem iv_mem {m} (a : m ≤ 65536) : ivD m ∈ (par fd h).C0 := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))
/-- a child verifier that serves the formats l -/
theorem regd {rk ns body VT} {l : List X} (a : rk < 65536 ∧ 0 < ns ∧ ns ≤ 65536 ∧ l.length ≤ 128) (b : (after body).isEmpty = true) (c : ∀ x ∈ l, okH (ro x) (tbl x) kk 1024 rk body 0 0 [] 0 false = true)
    (t : ∃ G C, Tag.tagK VT (l.map fun x => fd (ix x)) ns body G C = true) : Regd (nf fd h ix hx ro tbl) VT ⟨rk, ns, l.map fun x => fd (ix x), body⟩ := by
  refine ⟨std fd h a.1, iv_mem fd h a.2.2.1, a.2.1, List.isEmpty_iff.1 b, by simpa using a.2.2.2, List.forall_mem_map.2 fun x m => ⟨x, kk, rfl, fun rd j => ?_, c x m, ⟨fun _ _ _ _ => id, fun _ k => ⟨k, rfl⟩⟩, t⟩⟩
  have := j.2; have e : Fin.ofNat (n + 1) ((ix x * 2 ^ 22 + min rd 4095 * 1024 + j) / 2 ^ 22) = ix x := Fin.ext (by have := (ix x).2; simp only [Fin.ofNat]; rw [Nat.mod_eq_of_lt] <;> omega)
  simp only [e, kk]; rw [show min ((ix x * 2 ^ 22 + min rd 4095 * 1024 + j) / 1024 % 4096) 4095 = min rd 4095 by omega, show (ix x * 2 ^ 22 + min rd 4095 * 1024 + j) % 1024 = j by omega]
def nm (t : Nat) : String := String.ofList (List.replicate (t + 64) '#')
def dn (d : String) : Option TowerField.K := if 64 ≤ d.length ∧ d.length - 64 < 65536 then some (ctr (d.length - 64) 6 0) else none
theorem dn_nm {t} (a : t < 65536) : dn (nm t) = some (ctr t 6 0) := by simp [dn, nm, a]
@[reducible] noncomputable def hp (key : String → Leaf.Dg) : HP (par fd h) where
  key d := cvI (key d)
  kf d := d ≠ "list"
  dn := dn
  dn_ok d t e := by rw [dn] at e; obtain ⟨c, e⟩ := Option.ite_none_right_eq_some.1 e; rw [← Option.some.inj e]; have := (std fd h c.2).d; rw [ctD, LF] at this; exact ⟨_, this⟩
  st := by decide
  iv := ivD
  N := 65536
  iv_mem _ := iv_mem fd h
  iv_inj a x b y e := by have := of_inj (by omega) (by omega) (add_left_cancel (d2_inj e).2); omega
@[reducible] noncomputable def cfg (hd : List TowerField.K) (r : Nat) : Cfg := ⟨F2, inferInstance, φD, φD_inj, nm, "list", "agg", hd, r, 2 ^ 24, some ψQ⟩
theorem nm_ok {key hd r t} (a : t < 65536) : Nm (hp fd h key) (cfg hd r) t := ⟨_, dn_nm a, (std fd h a).d⟩
#print axioms regd
#print axioms nm_ok
end TowerProofs.SlotProgramsModel.ModelParams
