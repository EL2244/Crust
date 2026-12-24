import Vrf.Symmetric.Written.Proof.Counts
import Vrf.Symmetric.Proof.Drawn
/-! # The crate on bytes: simulators and the ideal permutation -/
noncomputable section
namespace Vrf.Symmetric
open Classical Vrf.Core Vole Qrom AsconVrf Function
open Common hiding beside right
open Cipher (Dg)
/-- Counts pass through a layer that lets further calls pass. -/
theorem calls_passed {I J Q G M α β : Type} {R : Q → Type} {RG : G → Type} {RM : M → Type} [∀ m, Fintype (RM m)] [∀ m, Nonempty (RM m)]
    (L : Layer I R α J RG β) {A : I → Prog (Q ⊕ M) (Two R RM) α} {o : Q → Bool} {o' : G → Bool} {n}
    (h : ∀ B : I → Prog Q R α, (∀ i, Law.Calls o (B i) n) → ∀ j, Law.Calls o' (L.run B j) n) (a : ∀ i, Law.Calls (onOracle o) (A i) n) (j) :
    Law.Calls (onOracle o') ((passingLayer RM L).run A j) n :=
  calls_of_drawn (d := fun _ => unif _) (fun _ r => PMF.mem_support_uniformOfFintype r) (drawn_layer _ L A j ▸ h _ (fun i => calls_drawn _ (a i)) j)
namespace Coded
variable (s : Size) {In : Type} {bytes : In → Bytes}
theorem owned : Writing.Owned (own s In) (typedWorld s) (world s) (Kept.law s In) := by
  refine ⟨show Via _ _ _ from ?_, fun | .inl (.inl _) | .inl (.inr (.inl _)) | .inl (.inr (.inr _)) | .inr _ => ⟨rfl, one_pos, fun _ => trivial⟩⟩
  have a : Via (beside (beside (.random (AsconVrf.law expand In)) (.random Cipher.ν)) (.random fun _ : (AsconVrf.PK × In) × Block => unif Dg))
      (.random (Kept.law s In)) _ := ((Via.randomTwo _ _ (μ := Proof.twoLaws _ _) (fun _ => rfl) fun _ => rfl).onLeft _).trans
    (Via.randomTwo _ _ (fun | .inl _ | .inr _ => rfl) fun _ => rfl)
  refine (((((Via.unassoc.onLeft _).trans (shift _ _ _)).trans (a.onLeft _)).trans Via.swap).trans ((Via.right (E := .random (Hashes.law s))).onLeft _)).congr ?_
  rintro ((_ | _ | _) | _) <;> rfl
theorem simulators : Simulators := fun s In bytes m hb =>
  ⟨fun M A => (writtenDelta _ _ _ _ _ _ _ _ _ _ _ _ _ (faithful s hb) _ _ _ _ M _ (owned s)).1 A, fun A j q d h =>
    ((writtenCounts _ _ _ _ _ _ _ _ _ _ _ _ _ (faithful s hb)).2 (by rintro ((((_ | _ | _) | _) | _ | (_ | _)) | _) <;> infer_instance)
      (by rintro ((_ | _) | (_ | _)) <;> infer_instance) ⟨()⟩ j q d h).1 _ A⟩
theorem bridge (H : Many.CrateBridge) : Bridge := fun s In _ bytes m ν hb hν A h q n l a b c d => by
  intro A' B C
  have f := faithful s hb
  have t {o : _ ⊕ _ → Bool} {o' : _ ⊕ _ → Bool} {k} (x : ∀ y x, o' (.inl x) → o (.inl y)) (y : ∀ c, o' (.inr c) = o (.inr c)) (e : ∀ i, Law.Calls (onOracle o) (A i) k) :=
    calls_passed ((writing s bytes).tester (back s bytes) (crowd s m) (Hashes.law s)) (fun B => f.calls _ x y B) e
  have low {o : _ → Bool} (e : ∀ x, o x → x.isLeft) (i) : Law.Calls (onOracle o) (A' i) q :=
    lawCalls_less (t (o' := Sum.isLeft) (fun _ _ _ => rfl) (fun _ => rfl) b i) fun | .inl x => e x | .inr _ => id
  have := H In m (setting s) ν (setting_crate s) (setting_wired s) hν A' h q q n l q ⟨layer_calls _ a,
    low fun | .inl _, _ => rfl, low fun | .inl _, _ => rfl, t (fun _ _ => id) (fun | .inl _ | .inr _ => rfl) c,
    t (fun _ _ => id) (fun | .inl _ | .inr _ => rfl) d, low fun | .inl _, _ => rfl⟩
  refine ⟨((written _ _ _ _ _ _ _ _ _ _ _ _ f (tabled_typed s) (tabled_world s)).2.2 _ (fun _ => unif Dg) _).1.trans_le
    (le_of_eq_of_le (congrArg _ (funext fun k => (drawn_layer _ _ A k).symm)) this.1), this.2.trans_eq ?_⟩
  rw [two_mul q]
theorem deltaBridge (H : Many.CrateDelta) : DeltaBridge := fun s In _ bytes m ν hb hν A h q n a b c => by
  intro A' B D C E I
  have f := faithful s hb
  have t {o : _ ⊕ _ → Bool} {o' : _ ⊕ _ → Bool} {k} (x : ∀ y x, o' (.inl x) → o (.inl y)) (y : ∀ c, o' (.inr c) → o (.inr c)) (e : ∀ i, Law.Calls (onOracle o) (A i) k) :=
    calls_passed ((writing s bytes).player (back s bytes) (crowd s m) (Hashes.law s) Prop) (fun B => f.plays _ x y B) e
  have low {o : _ → Bool} (e : ∀ x, o x → x.isLeft) (i) : Law.Calls (onOracle o) (A' i) q :=
    lawCalls_less (t (o' := Sum.isLeft) (fun _ _ _ => rfl) (fun _ => id) b i) fun | .inl x => e x | .inr _ => id
  have := H In m (setting s) ν (setting_crate s) (setting_wired s) hν A' h q q n q ⟨layer_calls _ a,
    low fun | .inl _, _ => rfl, low fun | .inl _, _ => rfl, t (fun _ _ => id) (fun _ => id) c, low fun | .inl _, _ => rfl⟩
  refine ⟨((simulators s In bytes m hb).1 _ _).trans_le (le_of_eq_of_le (congrArg _ (funext fun k => (drawn_layer _ _ A k).symm)) this.1), ?_⟩
  rw [two_mul q]; exact this.2
end Coded
end Vrf.Symmetric
