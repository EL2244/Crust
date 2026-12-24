import Vrf.Symmetric.Sets.Main
import Vrf.Symmetric.Many.Main
import Vrf.Symmetric.Secret.Witness.Bridges
/-! # The named players are the reductions for the frame

With Pins/Witness/BlindSecond.lean, no named player searches the keys. -/
noncomputable section
namespace Vrf.Symmetric.Sets
open Classical Vrf.Core Vole AsconVrf Vrf.Ascon
open Common hiding right Block PK
open Cipher (Dg)

/-- The listers for the crate, for hashed trees and for all sets are the reductions at the proofs that the theorems on hiding name.
For many owners, the players of the bridges have the chances of these reductions at Ascon's permutation. -/
def Players : Prop := (∀ In m, let μ := unif Dg
    (∀ u ν, let Γ' := aesSystem (params In u) Stmt.name 0; let Γ := Cipher.system₂ (params In u) (2 * ν)
      crateLister In u ν = (aesFrame In _).reduction Γ' Γ saltSubjects dress (Symmetric.wary _) True 0 μ ∧
      Many.crateLister In m u ν = Many.reduction (aesFrame In _) m Γ Γ' saltSubjects dress (Symmetric.wary _) True 0 μ) ∧
    (∀ G c s co t, let a := ((), fun _ _ => ())
      let Γ' := hashSystem (lean In G c s co 0) a Stmt.name; let Γ := leanHiding (lean In G c s co t) a
      hashedLister In G c s co t = (hashFrame In _).reduction Γ' Γ hashedSubjects dress .none False 0 μ ∧
      Many.hashedLister In m G c s co t = Many.reduction (hashFrame In _) m Γ Γ' hashedSubjects dress .none False 0 μ) ∧
    ∀ bytes ν A, Coded.allLister bytes m ν A = Many.reduction (Coded.jointFrame In) m ((Coded.sets In).system (2 * ν))
      (Coded.jointSystem In) (Coded.jointSubjects In) (Coded.dressAll In) (Coded.sets In).wary True 0 μ
      ((Coded.relay In m).run ((Coded.typer bytes m).run A))) ∧
  EachProof fun X e he h₁ h₂ _ Γ' => ∀ m (P : Type) rel (Γ : Nizk.System rel _ P _) J rc W once E,
    let F := frame X _ e he h₁ h₂; let C := keyedOn X _ e; let E' := beside E (.fixed (both Ascon.P)); let μ := unif Dg
    (∀ A : Many.Caller X e he h₁ h₂ m Γ', C.listingAny m E' (A.lister Γ J rc W once) =
      F.keyed.listingAny m E (Many.reduction F m Γ Γ' J rc W once (0 : Block) μ A.real)) ∧
    ∀ A : Many.Judge X e he h₁ h₂ m Γ', C.listingAny m E' (A.listed Γ J rc W once) =
      F.keyed.listingAny m E (Many.listed F m Γ' Γ J rc once W (0 : Block) μ A.real) ∧
      ∀ ω η, C.tellingAny m E' ω η (A.told Γ J rc once) = F.keyed.tellingAny m E ω η (Many.told F m Γ' Γ J rc once (0 : Block) μ A.real)
attribute [local irreducible] Frame.reduction Many.reduction in
theorem players : Players := ⟨fun _ _ => ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl⟩,
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun A => Many.at_ascon _ _ _ _ _ A ManyIdeal.Main.atAscon _, fun A =>
    ⟨Many.listed_at _ _ _ _ _ A ManyIdeal.Main.atAscon _, Many.told_at _ _ _ _ A ManyIdeal.Main.atAscon _⟩⟩⟩
/-- A guess of the joint system is a guess of Theorem C at the same query, for a simulated proof of its statement. The checks are the
verifier's, and the relay passes keys, calls of oracles and challenges on. -/
def Guesses : Prop := (∀ (F : Sets) t u z g, g ∈ (F.system t).guess u z → ∃ l p a m, ((g.1, l), p) ∈ u.1.zip u.2 ∧ ⟨a, some m⟩ ∈ l ∧
    ∃ z' v, z = ⟨spot a z', v⟩ ∧ g.2 ∈ (Cipher.padded _).guess m.σ m.π (m.note, fun j => p ⟨a, j⟩) ⟨z', reading a z' v⟩) ∧
  (∀ P, (Symmetric.wary P).audit = (Cipher.ops P).verify ∧ (Symmetric.wary P).salted = Cipher.salted) ∧
  ∀ In m, let L := Coded.relay In m; let ask (c) := call (R := (Many.users (Coded.jointFrame In) m (Coded.jointSystem In) Dg).Tests) c
    (∀ pk, L.first pk = pure (pk, ())) ∧ (∀ c u, L.host (.inl c) u = (·, u) <$> ask (.inl c)) ∧
    ∀ e u, L.host (.inr (.inr e)) u = (·, u) <$> ask (.inr (.inr e))
theorem guesses_pin : Guesses := by
  refine ⟨fun F t u z g h => ?_, fun _ => ⟨rfl, rfl⟩, fun _ _ => ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩
  obtain ⟨⟨⟨s, l⟩, p⟩, hy, h⟩ := List.mem_flatMap.1 (List.mem_of_mem_take h)
  obtain ⟨⟨a, _ | m⟩, hx, h⟩ := List.mem_flatMap.1 h
  · exact nomatch h
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
  refine ⟨l, p, a, m, hy, hx, ?_⟩
  rcases z with ⟨(_ | ⟨σ, δ⟩ | _ | _ | _ | _ | _) | c, v⟩
  case inr => exact ⟨.inr c, v, rfl, hb⟩
  case inl.coins => exact ⟨.inl (.coins σ δ), v, rfl, hb⟩
  all_goals exact nomatch hb
/-- At ν = 2, after 2^40 calls and requests, the error of each figure is at most 2^-35. -/
def Two : Prop := ∀ (In : Type) [Finite In], let c := 2 ^ 40; let μ := unif Dg
  (∀ (u : Setting) [Finite u.Lane], u.Crate → u.Wired → let E := beside (aesWorld In u) (.random fun _ => μ)
    (∀ A, AsconVrf.Spends A c c → ((crate In u).system ((crate In u).lasting 1 false true)).pseudorandom E (fun _ => μ) A ≤
      1 / 2 ^ 35 + (aesFrame In _).keyed.listing (aesWorld In u) (crateLister In u 2 A)) ∧
    ∀ A, AsconVrf.Spends A c c → ((crate In u).system ((crate In u).lasting 2 false true)).pseudorandom E (fun _ => μ) A ≤
      1 / 2 ^ 35 + (aesFrame In _).keyed.listingAny 2 (aesWorld In u) (Many.crateLister In 2 u 2 A)) ∧
  setsErr (2 ^ 10) (Coded.nvAll In) (1 / 2 ^ 128) 2 (c + 2 * 1920) (c * 3) + twinErr 2 ≤ 1 / 2 ^ 35
theorem two_small {N : ℝ} (h0 : 0 ≤ N) (h : N ≤ 2 ^ 70) :
    1 / 2 ^ 36 + N / 2 ^ 131 + ((2 : ℕ) * N / 2 ^ 128) ^ 2 + 2 / 2 ^ 130 ≤ 1 / 2 ^ 35 :=
  calc _ ≤ 1 / 2 ^ 36 + 2 ^ 70 / 2 ^ 131 + ((2 : ℕ) * 2 ^ 70 / 2 ^ 128) ^ 2 + (2 / 2 ^ 130 : ℝ) := by gcongr
    _ ≤ _ := by norm_num
attribute [local irreducible] Cipher.nvHide Coded.nvAll setsErr AsconVrf.Spends in
theorem two : Two := fun In _ => by
  intro c μ
  have hc : (c : ℝ) = 2 ^ 40 := by norm_num [c]
  refine ⟨fun u _ a b => ?_, ?_⟩
  · have v : (Cipher.nvHide (params In u) : ℝ) ≤ 2 ^ 23 := by exact_mod_cast nvHide_le In u a
    refine ⟨fun A s => ((crateFigure In u 2 _ a b (.inl ⟨rfl, rfl⟩) A _ _ s).1 (by norm_num [c])).trans (add_le_add_left
      ((le_add_of_nonneg_right (by positivity)).trans (two_small (by positivity) ?_)) _),
      fun A s => ((Many.Main.crateFigure In 2 u 2 _ a b (.inl ⟨rfl, rfl⟩) A _ _ s).1 (by norm_num [c]) (by norm_num)).trans (add_le_add_left
        (two_small (by positivity) ?_) _)⟩ <;> rw [hc] <;> push_cast <;> linarith
  · have v : (Coded.nvAll In : ℝ) ≤ 2 ^ 23 := by exact_mod_cast (Coded.proves.2 In).2
    refine (Main.allFigure In 2 2 c c _ (.inl ⟨rfl, rfl⟩) (by norm_num [c]) (by norm_num)).trans (two_small (by positivity) ?_)
    rw [hc]; push_cast; linarith
end Vrf.Symmetric.Sets
