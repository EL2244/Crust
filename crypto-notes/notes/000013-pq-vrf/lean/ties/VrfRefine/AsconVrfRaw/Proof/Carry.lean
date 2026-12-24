import VrfRefine.AsconVrfRaw.Proof.World
import VrfRefine.AsconVrf.Main
import VrfRefine.AsconVrf.Witness
import Vrf.Symmetric.AnyKey.Main
/-! # The games, and the bounds -/
noncomputable section
namespace VrfRefine.AsconVrfRaw
open Classical Aeneas Aeneas.Std ascon_vrf Vrf Vrf.Core Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded AsconVrf
open Common (Prog Env)

theorem carries_of (h : Fits) : Carries := fun L p X hL c => by
  let r := (bridge L (size p)).read
  let k G : Raw.SchemeCode ((model (size p)).via r) :=
    ⟨(coded (X G) p).keygen, (coded (X G) p).eval, (coded (X G) p).prove, (coded (X G) p).verify⟩
  have fit G : (k G).Fits (.fixed G) := (c G).elim fun i => have := @h (X G) p _ i
    ⟨agree this.1, fun _ _ _ => agree (this.2.1 _ _ _), fun _ _ _ _ => agree (this.2.2.1 _ _ _ _), fun _ _ _ => agree (this.2.2.2 _ _ _)⟩
  have ⟨a, b, c, d, e, f, f'⟩ := Raw.coded.2.1 _ _ _ _ _ _ _ (exact hL) _ averages (model (size p)).toVerifier (fun G => (k G).verify) fun G => (fit G).2.2.2
  have ⟨g, u⟩ := Raw.coded.2.2.1 _ _ _ _ _ _ _ (exact hL) _ averages (model (size p)) k fit
  exact ⟨a, b, c, d, e, f, f', fun x => g x (), fun U => ⟨(u U).1.1, (u U).1.2.1, (u U).1.2.2, (u U).2⟩⟩
theorem unique_of (h : Carries) : Unique := fun L p X hL c =>
  have ⟨c1, c2, _, c4, _, c6, _⟩ := h L p X hL c
  have B := (AnyKey.onBytes (size p) _ text text_injective).2.2.1
  have : Nonempty (Slice U8) := ⟨.new _⟩
  have : Nonempty (model (size p)).Claim := ⟨⟨.replicate 56 0, rfl⟩, .new _, []⟩
  have : Nonempty ((model (size p)).Claim × (model (size p)).Proof) := ⟨this.some, []⟩
  ⟨plain, fun e => ⟨fun m A u l => ⟨_, B.wrong e m _ (fits_layer (holds hL) u) (short_layer l), c1 plain _ A⟩,
    fun A u => ⟨_, B.forks e _ (fits_layer (holds hL) u), c2 A⟩, fun T A r u h0 hm => ⟨_, B.hits e T _ r (fits_layer (holds hL) u) h0 hm, c4 T A⟩,
    fun m N χ w A ε u h0 hm => ⟨_, sub_le_iff_le_add'.2 ((B.steers e m N χ w _ ε (fits_turn (holds hL) u) h0 hm).trans_eq (add_assoc ..)),
      averages.2 _ _ _ _ (c6 m N χ w A).1 ((c6 m N χ w A).2 _)⟩⟩⟩
theorem complete_of (h : Carries) : Complete := fun L p X hL c U =>
  have ⟨_, _, _, c4, c5, _⟩ := (h L p X hL c).2.2.2.2.2.2.2.2 U
  have B := (AnyKey.onBytes (size p) _ text text_injective).2.2.2
  ⟨fun A => B.errs U _ ▸ c5 A, fun due A => ⟨_, B.gaps U due _, c4 due A⟩⟩
theorem hides_of (h : Carries) : Hides := fun L p X hL c => by
  intro ν A q n hq hn
  have e {X Y Z : Type} : (onRequest : X ⊕ Y ⊕ Z → Bool) = Common.onSide Sum.isLeft := funext fun x => by rcases x with _ | _ | _ <;> rfl
  have e' {X Y Z : Type} : (onChallenge : X ⊕ Y ⊕ Z → Bool) = Common.onSide Sum.isRight := funext fun x => by rcases x with _ | _ | _ <;> rfl
  have a := ((h L p X hL c).2.2.2.2.2.2.2.2 _).2.1 (fun _ => uniform) A
  choose X₀ c₀ using AsconVrf.Witness.computes_met (size p)
  have b := AsconVrf.Main.hides p X₀ c₀ ν ((bridge L (size p)).turn A) q n ((calls_turn (holds hL)).1 hq) fun k => by
    rw [e]; exact (calls_turn (holds hL)).2 _ (fun k => e ▸ hn k) k
  have v := ((AsconVrf.Main.carries.2 p X₀ c₀).2.2.2.2.2.2.2.2 _).2.2.1 (fun _ => uniform) ((bridge L (size p)).turn A)
  refine ⟨_, a, fun hν => v.symm.trans_le (b.1 hν), fun ε hε => ⟨fun l => v.symm.trans_le ((b.2 ε hε).1 l), fun l pk hl => (b.2 ε hε).2 l pk fun k => ?_⟩⟩
  rw [e']; exact (calls_turn (holds hL)).2 _ (fun k => e' ▸ hl k) k
theorem counts : Counts := fun _ _ h => ⟨still (holds h), fun _ _ _ _ _ _ => calls_turn (holds h)⟩
theorem allSets_of (h : Fits) : AllSets := fun L X hL c e => by
  obtain ⟨T, t, w, f⟩ := AnyKey.allSets _ text text_injective
  have V := Raw.coded.2.1 _ _ _ _ _ _ _ (exact_wide hL) _ averages (anySet text) (fun G => (anyCode (X G)).verify) fun G k x π => by
    obtain ⟨s, π⟩ := π
    dsimp only
    rw [Common.via_via, funext trim_read]
    have a (p) := (c G (size p)).elim fun i => agree (L := L) ((@h (X G) p _ i).2.2.2 k x π)
    cases s
    exacts [a .Recommended, a .Fast, a .Slow]
  have : Nonempty (Slice U8) := ⟨.new _⟩
  have : Nonempty (anySet text).Claim := ⟨⟨.replicate 56 0, rfl⟩, .new _, .fast, []⟩
  have : Nonempty ((anySet text).Claim × (anySet text).Proof) := ⟨this.some, .fast, []⟩
  have sum (g : Size → ℝ) : ∑ s ∈ {.recommended, .fast, .slow}, g s = g .recommended + g .fast + g .slow := by
    rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp), add_assoc]
  simp only [sum]
  refine ⟨fun s p m A u l => ⟨_, w e m _ (fits_layer (holds_wide hL) u) (short_layer l), ?_⟩,
    fun A u => ⟨_, f e _ (fits_layer (holds_wide hL) u), V.2.1 A⟩⟩
  have e : Raw.truth p (truth s) = Raw.truth plain T := by
    unfold Raw.truth; congr 1; funext k x
    rw [t s]
    exact ((Common.via_via ..).trans (congrArg (Prog.via · _) (funext trim_read))).symm
  rw [e]; exact V.1 plain T A
theorem carriesAll_of (h : Fits) : CarriesAll := fun L hL => by
  refine ⟨still (holds_wide hL), fun _ _ _ _ _ _ => calls_turn (holds_wide hL), fun _ => trim_read, fun X c U μ A => ?_⟩
  let k G : Raw.SchemeCode ((anyScheme text).via (bridgeBy L Use.wide).read) :=
    ⟨(allCoded (X G)).keygen, (allCoded (X G)).eval, (allCoded (X G)).prove, (allCoded (X G)).verify⟩
  have fit G : (k G).Fits (.fixed G) :=
    have := fits_all (@h) (X G) (wide G) fun s => narrow_wide s G ▸ c G s
    ⟨agree_wide this.1, fun _ _ _ => agree_wide (this.2.1 _ _ _), fun _ _ _ _ => agree_wide (this.2.2.1 _ _ _ _),
      fun _ _ _ => agree_wide (this.2.2.2 _ _ _)⟩
  exact ((Raw.coded.2.2.1 _ _ _ _ _ _ _ (exact_wide hL) _ averages (anyScheme text) k fit).2 U).1.2.1 μ A
theorem hidesAll_of (h : CarriesAll) : HidesAll := fun L X hL c m ν => by
  intro b U A q n hq hn
  have e {X Y Z : Type} : (onRequest : X ⊕ Y ⊕ Z → Bool) = Common.onSide Sum.isLeft := funext fun x => by rcases x with _ | _ | _ <;> rfl
  have e' {X Y Z : Type} : (onChallenge : X ⊕ Y ⊕ Z → Bool) = Common.onSide Sum.isRight := funext fun x => by rcases x with _ | _ | _ <;> rfl
  have a := (h L hL).2.2.2 X c U (fun _ => uniform) A
  have ⟨b₁, b₂, b₃⟩ := bounds_all m ν (b.turn A) q n ((calls_turn (holds_wide hL)).1 hq) (fun k => by
    rw [e]; exact (calls_turn (holds_wide hL)).2 _ (fun k => e ▸ hn k) k) rfl
  refine ⟨_, a, b₁, b₂, fun l pk hl => b₃ l pk fun k => ?_⟩
  rw [e']; exact (calls_turn (holds_wide hL)).2 _ (fun k => e' ▸ hl k) k
end VrfRefine.AsconVrfRaw
