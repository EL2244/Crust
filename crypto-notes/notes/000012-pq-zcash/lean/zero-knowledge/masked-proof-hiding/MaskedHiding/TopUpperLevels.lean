import MaskedHiding.TopUniformWords
open Finset Classical Module
noncomputable section
namespace MaskedHiding
open Reproofs Law
namespace Top
variable {s : Shape} {E K In : Type} [Field E] [Field K] [Algebra (ZMod 2) E] [Algebra E K]
  [Algebra (ZMod 2) K] [IsScalarTower (ZMod 2) E K]
variable (P : Prog s E K In) (c : Coins s E K In) {T : Type} (ev : T → Pl s → E)
variable [Finite K] [Finite E] {M : Type} (U : Upper (s := s) (E := E) (K := K) M T)

def wordsOf {T' : Type} (v : Vw s E K T') : Words s K :=
  (((v.1.1, v.1.2.1, v.2.1.2), pinWords c (pinTab c v.1.2.2.2 v.2.1.1)),
    fun j => ∑ ρ, eqw c.zr ρ * v.1.2.2.2 ρ j + v.2.1.1 j)

def rdUp {T' : Type} (v : Vw s E K T') : List K → List (Words s K ⊕ M)
  | [] => [.inl (wordsOf c v)]
  | a :: cs => .inr (U.up (a :: cs) v.1.1 v.2.2.1) :: rdUp v cs

theorem zOf_cons (a b : K) (cs) : zOf (a :: b :: cs) = zOf (b :: cs) := by
  simp [zOf, List.getLast?_cons_cons]

theorem msg_nil {T' : Type} (md u x) (v : Vw s E K T') (h1 : v.1.1 = pub P c u x)
    (h2 : v.1.2.1 = c0 P c u x) (h3 : v.1.2.2.2 = Rj c (tab P u x))
    (h4 : v.2.1 = (atPin c (piR x), cw P c md u x)) : U.msg P c md u x [] = .inl (wordsOf c v) := by
  simp only [Upper.msg, if_true, wordsOf, h1, h2, h3, h4]
  congr 2; funext j; rw [d1, atPin_D1]

theorem msgs_up {T' : Type} (ev : T' → Pl s → E) (md u x) (z : K) : ∀ cs : List K, cs.length < U.r →
    (cs ≠ [] → zOf cs = z) → msgs (U.msg P c md u x) cs
      = rdUp c U (view P {c with z := z} ev u x (cw P c md u x)) cs
  | [], _, _ => by
    simp only [msgs, fed, rdUp]
    rw [msg_nil P c U md u x (view P {c with z := z} ev u x (cw P c md u x)) rfl rfl rfl rfl]
  | a :: cs, h, hz => by
    have ih := msgs_up ev md u x z cs (by simp at h; omega) (by
      rcases cs with _ | ⟨b, cs⟩
      · simp
      · intro _; rw [← zOf_cons a]; exact hz (by simp))
    simp only [rdUp, ← ih]
    show U.msg P c md u x (a :: cs) :: msgs (U.msg P c md u x) cs = _
    rw [Upper.msg, if_neg (by simp), if_pos h, hz (by simp)]; rfl

theorem T4_comp {T' : Type} (e : T' → T) (he : Function.Injective e) (h : T4 c ev) :
    T4 c fun t => ev (e t) := by
  refine ⟨fun τ => ?_, h.2⟩
  obtain ⟨g, hg⟩ := h.1 (Function.extend e τ.1 0, τ.2)
  refine ⟨g, Prod.ext (funext fun t => ?_) (by have := congrArg Prod.snd hg; exact this)⟩
  simpa [he.extend_apply] using congrFun (congrArg Prod.fst hg) (e t)

theorem T2_TX (h : T2 c) : TX c := by
  refine eq_top_iff.mpr fun a _ => ?_
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp
    (show ((a, 0) : K × K) ∈ _ by rw [h]; trivial)
  exact (Submodule.mem_span_range_iff_exists_fun _).mpr
    ⟨b, by simpa [Prod.fst_sum] using congrArg Prod.fst hb⟩

def Upper.early [Finite T] (hr : 0 < U.r) (h1 : T1a P c) (h2 : T2 c) (h3 : T3 c)
    (h4 : T4 c (Empty.elim : Empty → Pl s → E)) : Early P K (Words s K ⊕ M) where
  stage cs := if cs = [] then 4 else 5
  co cs := {c with z := zOf cs}
  Pt cs := {_t : Set.range (U.pts cs) // cs.length = U.r}
  fin _ := inferInstance
  ev _ t := t.1.1
  Ps := U.Ps c
  tests cs h := by
    refine ⟨fun _ => ?_, fun _ => h1, fun _ => T2_TX c h2, fun _ => ⟨h2, h3⟩, fun k => h.2.1 ?_⟩
    · by_cases e : cs.length = U.r
      · exact T4_comp c _ Subtype.val Subtype.val_injective (h.2.2 e)
      · have := T4_comp c _ (fun t : {_t : Set.range (U.pts cs) // cs.length = U.r} => (e t.2).elim)
          (fun t => (e t.2).elim) h4
        show T4 c _
        convert this using 1
        funext t; exact (e t.2).elim
    · rintro rfl; simp at k
  msg := U.msg P c
  rd cs v := if e : cs.length = U.r then
      .inr (U.last cs v.1.1 v.2.2.1 (fun ρ t => v.1.2.2.1 ρ ⟨⟨_, t, rfl⟩, e⟩) fun t => v.2.2.2 ⟨⟨_, t, rfl⟩, e⟩)
        :: rdUp c U v cs.tail
    else rdUp c U v cs
  reads md u x cs h := by
    rcases cs with _ | ⟨a, cs⟩
    · rw [dif_neg (by simp; omega)]
      simp only [msgs, fed, rdUp]
      congr 1
      exact msg_nil P c U md u x _ rfl rfl rfl rfl
    · have hl := h.1
      simp only [List.cons_ne_nil, if_false]
      split_ifs with e
      · show U.msg P c md u x (a :: cs) :: msgs (U.msg P c md u x) cs = _
        rw [Upper.msg, if_neg (by simp), if_neg (by omega), msgs_up P c U
          (fun t : {_t : Set.range (U.pts (a :: cs)) // (a :: cs).length = U.r} => t.1.1) md u x (zOf (a :: cs)) cs
          (by simp at e; omega) (by
            rcases cs with _ | ⟨b, cs⟩
            · simp
            · intro _; rw [zOf_cons])]
        rfl
      · exact msgs_up P c U _ md u x _ _ (by omega) fun _ => rfl
end Top
end MaskedHiding
