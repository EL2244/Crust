import VrfRefine.AsconVrfRaw.Statement
import VrfRefine.AsconVrf.Proof.GamesMean
import VrfRefine.AsconVrfHash.Main
import VrfRefine.Raw.Main
import Vrf.Symmetric.Proof.BytesBits
/-! # The bridge is exact, and Avg is the mean in its world -/
noncomputable section
namespace VrfRefine.AsconVrfRaw
open Classical Vrf Vrf.Core Vrf.Core.Proof Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded AsconVrf MeasureTheory
open Common hiding beside right
open Cipher (Blk Dg AesAns)
open AsconVrfHash (string cipher)
open Vrf.Math (bit)
open scoped BigOperators
variable {L : ℕ} {s : Size} {α : Type} {w : Use → ℕ}

theorem unif_start {n : ℕ} (h : n ≤ 8 * L) :
    (unif (Fin L → Fin 256)).map (fun v => AsconVrfHash.start n fun i => if h : i < L then v ⟨i, h⟩ else 0) = unif (Bits (Fin n)) := by
  let e (v : Fin L → Fin 256) (j : Fin L × Fin 8) : ZMod 2 := bit (v j.1).val j.2
  have inj : e.Injective := fun v w q => funext fun i => Fin.ext (Nat.eq_of_testBit_eq fun j => by
    by_cases l : j < 8
    · exact bit_inj.1 (congrFun q (i, ⟨j, l⟩))
    · have p : 256 ≤ 2 ^ j := Nat.pow_le_pow_right (n := 2) (by omega) (not_lt.1 l)
      rw [Nat.testBit_lt_two_pow ((v i).2.trans_le p), Nat.testBit_lt_two_pow ((w i).2.trans_le p)])
  have bij : e.Bijective := (Fintype.bijective_iff_injective_and_card e).2 ⟨inj, by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, ZMod.card]; rw [mul_comm, pow_mul]; norm_num⟩
  let at' (i : Fin n) : Fin L × Fin 8 := (⟨i / 8, by omega⟩, ⟨i % 8, by omega⟩)
  have a : at'.Injective := fun i j q => by simp only [at', Prod.mk.injEq, Fin.mk.injEq] at q; omega
  refine .trans ?_ ((Raw.Proof.unif_comp (A := ZMod 2) a).trans (by congr!))
  refine .trans ?_ (congrArg (PMF.map _) ((unif_map_equiv (Equiv.ofBijective e bij)).trans (by congr!)))
  rw [PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun v => funext fun i => ?_)
  simp only [AsconVrfHash.start, dif_pos (show i.val / 8 < L by omega)]; rfl
theorem bits_le (u : Use) : u.bits s ≤ 320 := by cases u <;> cases s <;> decide
theorem wide_le (u : Use) : u.wide ≤ 320 := by cases u <;> decide
abbrev cells (L : ℕ) (w : Use → ℕ) := Raw.single (B := Shake L) (fun _ => True) (Sum.map string id) (cut w)
def laws (w : Use → ℕ) : (z : Use × Bytes ⊕ Bytes) → PMF (Cuts w z) | .inl _ => unif (Bits _) | .inr _ => unif Dg
/-- L bytes hold all cuts. -/
def Holds (L : ℕ) (w : Use → ℕ) : Prop := 32 ≤ L ∧ ∀ u, w u ≤ 8 * L
theorem holds (h : 40 ≤ L) : Holds L (Use.bits s) := ⟨by omega, fun u => by have := bits_le (s := s) u; omega⟩
theorem holds_wide (h : 40 ≤ L) : Holds L Use.wide := ⟨by omega, fun u => by have := wide_le u; omega⟩
theorem sound (h : Holds L w) : (cells L w).Sound (fun _ => unif _) (laws w) 1 :=
  (Raw.reads.2.1 _ _ (Shake L) (Cuts w) _ _ (cut w) (fun _ => unif _) (laws w)
    (fun _ _ _ _ e => (AsconVrfHash.hashes_separate.sumMap Function.injective_id) e) (by
    rintro (z | z) -
    exacts [unif_start (h.2 z.1), unif_start (L := L) (n := 256) (by have := h.1; omega)])).1
abbrev ciphers := Vrf.Core.beside (idealCipher Blk Blk) (idealCipher Dg Blk)
def raw (L : ℕ) : Env _ (Calls L) := Vrf.Core.beside (.random fun _ => unif _) ciphers
theorem exactBy (h : Holds L w) : (bridgeBy L w).Exact (raw L) (Vrf.Core.beside (.random (laws w)) ciphers) :=
  (Raw.further _ _ _ _ _).1 _ _ ciphers _ _ ((Raw.reads.1 _ _ _ _ _ _ _ _ (sound h)).2.1 fun _ => by simp [cells, Raw.single])
theorem exact (h : 40 ≤ L) : (bridge L s).Exact (raw L) (world s) := by
  rw [world, show Hashes.law s = laws (Use.bits s) from funext fun | .inl _ | .inr _ => rfl]; exact exactBy (holds h)
theorem exact_wide (h : 40 ≤ L) : (bridgeBy L Use.wide).Exact (raw L) wideWorld := by
  rw [wideWorld, show WideHashes.law = laws Use.wide from funext fun | .inl _ | .inr _ => rfl]; exact exactBy (holds_wide h)
theorem plain (x) : NoDraw ((bridgeBy L w).read x) := by
  rcases x with x | c
  exacts [Hop.noDraw_via (Raw.Proof.noDraw_read x) fun _ _ => trivial, fun _ => trivial]
theorem trim_read (y) : (trim s y).via (bridgeBy L Use.wide).read = (bridge L s).read y := by
  rcases y with (z | x) | c
  · rw [trim, via_map, via_call]
    simp only [bridgeBy, Raw.Bridge.beside, Raw.Cells.bridge, left, via_map, Functor.map_map]; rfl
  · exact via_call ..
  · exact via_call ..
theorem eval_read (G : Oracle L) (x) : Hop.eval G ((bridge L s).read x) = tablesOf s G x := by
  rcases x with x | c
  · refine (Hop.eval_via ..).trans ((Raw.Proof.eval_read _ x).trans ?_)
    simp [Raw.single, Raw.pick, tablesOf]
  · rfl
theorem agree {G : Oracle L} {p p' : Prog Coded.Raw (Ans s) α} (h : Agree (.fixed (tablesOf s G)) p p') :
    Agree (.fixed G) (p.via (bridge L s).read) (p'.via (bridge L s).read) := by
  rw [agreeFixed] at h ⊢
  rwa [fixed_via _ plain, fixed_via _ plain, funext (eval_read G)]
/-- The tables that the three sets share. -/
def wide (G : Oracle L) : Shared | .inl z => cut Use.wide z (G (.inl (z.map string id))) | .inr c => G (.inr c)
theorem narrow_wide (s) (G : Oracle L) : narrow s (wide G) = tablesOf s G := funext fun | .inl (.inl _) | .inl (.inr _) | .inr _ => rfl
theorem agree_wide {G : Oracle L} {p p' : Prog Coded.Raw Wide α} (h : Agree (.fixed (wide G)) p p') :
    Agree (.fixed G) (p.via (bridgeBy L Use.wide).read) (p'.via (bridgeBy L Use.wide).read) := by
  have e (x) : Hop.eval G ((bridgeBy L Use.wide).read x) = wide G x := by
    rcases x with x | c
    · refine (Hop.eval_via ..).trans ((Raw.Proof.eval_read _ x).trans ?_)
      simp [Raw.single, Raw.pick, wide]
    · rfl
  rw [agreeFixed] at h ⊢
  rwa [fixed_via _ plain, fixed_via _ plain, funext e]
theorem averages : Raw.Averages Avg (raw L) := by
  refine ⟨fun p => ⟨_, (pr_ciphers _ p).symm, fun a b => ?_⟩, ?_⟩
  · refine (congrArg (Raw.Mean _ · _) (funext fun g => ?_)).mp ((Raw.coded.1 _ (Shake L) fun _ => unif _).1 _)
    dsimp only
    rw [Math.fixed_pr, Math.fixed_pr, via_via]
    exact congrArg (fun l : PMF Prop => (l True).toReal) (Math.fixed_via g _ _ (fun | .inl _ | .inr (.inl _) | .inr (.inr _) => rfl) p)
  · rintro f f' _ _ ⟨v, rfl, h⟩ ⟨v', rfl, h'⟩
    refine ⟨fun a b => v a b - v' a b, ?_, fun a b => (Raw.coded.1 _ (Shake L) fun _ => unif _).2 _ _ _ _ (h a b) (h' a b)⟩
    simp only [Finset.expect_sub_distrib]
theorem standard : Standard := fun s L h => funext fun
  | .inl (.inl z) => funext fun i => by
      have := bits_le (s := s) z.1; have := i.2
      simp only [tablesOf, cut, AsconVrfHash.fips, AsconVrfHash.start, Sum.map_inl, dif_pos (show i.val / 8 < L by omega)]
  | .inl (.inr z) => funext fun i => by
      simp only [tablesOf, cut, AsconVrfHash.fips, AsconVrfHash.start, Sum.map_inr, dif_pos (show i.val / 8 < L by omega), id]
  | .inr (.inl _) | .inr (.inr _) => rfl

/-! ## Counts -/
theorem still (h : Holds L w) : (bridgeBy L w).Still 1 2 := by
  rintro (y | c) t
  · obtain ⟨f, u, v, e⟩ := (Raw.reads.1 _ _ _ _ _ _ _ _ (sound h)).2.2.1 y t
    refine ⟨f.via (Raw.Proof.wide AesAns), Raw.Proof.reads_wide (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) u,
      Raw.Proof.plain_iff (Raw.Proof.reads_wide (o := Vrf.Qrom.all) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (.of_plain v fun _ _ => rfl)), (Raw.Proof.backs_inl _ y t).trans ?_⟩
    rw [e, via_map]; rfl
  · exact ⟨call (R := Two (Two (Cuts w) AesAns) (bridgeBy L w).V) (.inl (.inr c)), ⟨rfl, le_rfl, fun _ => trivial⟩, ⟨rfl, two_pos, fun _ => trivial⟩, rfl⟩
instance (y) : Nonempty (Calls L y) := by rcases y with _ | _ | _ <;> infer_instance
instance (y) : Finite (Two (Cuts w) AesAns y) := by rcases y with (_ | _) | _ | _ <;> infer_instance
theorem costs (h : Holds L w) : (bridgeBy L w).Costs Vrf.Qrom.all Vrf.Qrom.all 1 := ((Raw.lifts _ _ _ _ _ Unit Unit).2.2 1 2 (still h)).1
theorem calls_turn (h : Holds L w) {I C : Type} {RC : C → Type} {A : I → Prog _ (Two (Calls L) RC) α} {n} :
    ((∀ i, Law.Calls Sum.isLeft (A i) n) → ∀ i, Law.Calls Sum.isLeft ((bridgeBy L w).turn A i) n) ∧
    ∀ m : C → Bool, (∀ i, Law.Calls (onSide m) (A i) n) → ∀ i, Law.Calls (onSide m) ((bridgeBy L w).turn A i) n := by
  have l := (Raw.lifts _ _ _ _ (bridgeBy L w) I α).2.1 C RC
  have k := (Raw.lifts _ _ _ _ ((bridgeBy L w).beside RC) I α).1
  have e {X : Type} : (onBelow Vrf.Qrom.all : X ⊕ C → Bool) = Sum.isLeft := funext fun x => by cases x <;> rfl
  exact ⟨fun u i => by simpa only [e, one_mul] using k _ _ 1 A n (l.1 _ _ 1 (costs h)) (by simpa only [e] using u) i,
    fun m u i => by simpa only [one_mul] using k _ _ 1 A n (l.2 m) u i⟩
theorem fits_turn (h : Holds L w) {C : Type} {RC : C → Type} [∀ c, Nonempty (RC c)] [Nonempty α] {A : Unit → Prog _ (Two (Calls L) RC) α}
    {e : Effort} (u : e.Fits Sum.isLeft (A ())) : e.Fits Sum.isLeft ((bridgeBy L w).turn A ()) := by
  rcases e with n | ⟨q, d, n⟩
  · exact (calls_turn h).1 (fun _ => u) ()
  · have e {X : Type} : (Sum.elim Vrf.Qrom.all fun _ => false : X ⊕ C → Bool) = Sum.isLeft := funext fun x => by cases x <;> rfl
    have := ((Raw.finer.2 _ _ _ _ (bridgeBy L w) Unit C α RC Vrf.Qrom.all Vrf.Qrom.all (fun _ => false) (fun _ => false) 1 2).2 (still h)).2
      nofun nofun (costs h) 1 q d n A (by rw [e]; exact (Vrf.Qrom.plays ..).2.2.2.1 _ u)
    simp only [e, max_self, one_mul] at this
    exact ((Vrf.Qrom.plays ..).2.2.2.2 _ this).1 ()
theorem fits_layer (h : Holds L w) [Nonempty α] {A : Unit → Prog _ (Calls L) α} {e : Effort} (u : e.Fits Vrf.Qrom.all (A ())) :
    e.Fits Vrf.Qrom.all ((bridgeBy L w).layer.run A ()) := by
  rcases e with n | ⟨q, d, n⟩
  · simpa only [one_mul, Effort.Fits] using (Raw.lifts _ _ _ _ (bridgeBy L w) Unit α).1 _ _ 1 A n (costs h) (fun _ => u) ()
  · have e {X Y : Type} : (Sum.elim Vrf.Qrom.all Vrf.Qrom.all : X ⊕ Y → Bool) = Vrf.Qrom.all := funext fun x => by cases x <;> rfl
    have R := Raw.reads.1 _ _ _ _ _ _ _ _ (sound h)
    have : ∀ x, Finite (Cuts w x) := by rintro (_ | _) <;> infer_instance
    have : ∀ c, Nonempty (AesAns c) := by rintro (_ | _) <;> infer_instance
    have := ((Raw.finer.2 _ _ _ _ _ Unit _ α AesAns Vrf.Qrom.all Vrf.Qrom.all Vrf.Qrom.all Vrf.Qrom.all 1 2).2 R.2.2.1).2
      (by rintro (_ | _) - <;> infer_instance) (fun _ _ => rfl) (R.2.2.2.2.2 _ _ fun _ _ _ _ _ _ => rfl) 1 q d n A
      (by rw [e]; exact (Vrf.Qrom.plays ..).2.2.2.1 _ u)
    simp only [e, max_self, one_mul] at this
    exact ((Vrf.Qrom.plays ..).2.2.2.2 _ this).1 ()
theorem short_layer {m} {A : Unit → Prog _ (Calls L) (List α)} (u : Short m A) : Short m ((bridgeBy L w).layer.run A) :=
  leaves_map' (leaves_served (P := (·.length ≤ m)) (leaves_map' (leaves_served u _ _) fun _ h => h) _ _) fun _ h => h
end VrfRefine.AsconVrfRaw
