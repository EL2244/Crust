import Solution
import Games.N000007.Given
import Games.N000007.Textbook
/-! The game of note 000007 on the binaries over a permutation contains `valueP`. -/
namespace Games.N000007
open Games.Rational MlDsa MlDsa.Signer MlDsa.Sponge MlDsa.Orc MlDsa.Pins MlDsa.Processor Classical
open OnProgram (entry fine)
open Problems (bytesOf)
open Textbook (said)
variable {X : Type} (x : X) (quick : Bool) (D : Skel.Dist Seed)

/-- The forger in the game on calls: it names `x` with each command, draws rnd from `D` and reads only the replies. -/
def rest : Asks (Octets × Bytes) → AdvP X
  | .ret o => .ret (0, o.1, octets o.2)
  | .ask (.inl M) k => .coin D fun rnd => .ask (.inl (.sign 0 quick false M rnd, x)) fun a => rest (k (.inl (a.elim said fun _ => [])))
  | .ask (.inr p) k => .ask (.inr p) fun a => rest (k (.inr (a.elim (fun _ _ => 0) id)))
  | .coin d k => .coin d fun b => rest (k b)
def onCalls (A : Bytes → Asks (Octets × Bytes)) : AdvP X := .ask (.inl (.make, x)) fun a => rest x quick D (A (a.elim said fun _ => []))

/-- It keeps every budget, beside the cost of the key. -/
theorem onCalls_budget (c : (Cmd × X) ⊕ PQ → Nat) (c' : Octets ⊕ PQ → Nat) (A) (n) (hA : ∀ pk, Budget c' (A pk) n)
    (h1 : ∀ p, c (.inr p) ≤ c' (.inr p)) (h2 : ∀ M r, c (.inl (.sign 0 quick false M r, x)) ≤ c' (.inl M)) :
    Budget c (onCalls x quick D A) (c (.inl (.make, x)) + n) := by
  refine ⟨Nat.le_add_right .., fun a => ?_⟩
  rw [Nat.add_sub_cancel_left]
  replace hA := hA (a.elim said fun _ => [])
  dsimp only
  generalize A _ = T at hA
  induction T generalizing n with
  | ret => trivial
  | coin d f ih => exact fun b s => ih b n (hA b s)
  | ask q f ih =>
    match q with
    | .inl M => exact fun r _ => ⟨Nat.le_trans (h2 M r) hA.1, fun a => (ih _ _ (hA.2 _)).mono (by have := h2 M r; omega)⟩
    | .inr p => exact ⟨Nat.le_trans (h1 p) hA.1, fun a => (ih _ _ (hA.2 _)).mono (by have := h1 p; omega)⟩

attribute [local irreducible] Fips.verify Fips.sign Fips.keyGen MlDsa.hash Lang.marks

theorem replies_on (π) {x : Bool × Shell Entry} (ok : x.2.Ok (signer entry x.1) entry) {e M sk r} (f : Fit e [[], M, sk, r])
    (hM : M.length ≤ 2 ^ 32) : ∃ l, Gives (sponge π) (resultsOn (signer entry) entry OnBinary.place π x e [[], M, sk, r]) l ∧
      reply l = reply (Lang.marks (sponge π) (entry e) [[], M, sk, r]) := by
  obtain ⟨u, -, b, c⟩ := Join.call_on fine (fun i => (OnBinary.carried i).1) (fun i => (Free.over i).1) π ok f (Join.fit_small f hM)
  exact ⟨_, by rw [c]; rfl, by rw [← Join.reply_noLeak, noLeak_replace, b]⟩

/-- A forger of the standard game that asks for messages of at most 2^31 bytes wins at least as often against each binary. -/
theorem valueP_le {x : Bool × Shell Entry} (ok : x.2.Ok (signer entry x.1) entry) (strong : Bool) (A)
    (hA : ∀ pk, Budget (Sum.elim (fun M : Octets => if M.length ≤ 2 ^ 31 then 0 else 1) fun _ => 0) (A pk) 0) : valueP D strong A ≤
      Sponge.wins (fun π w c => step (resultsOn (signer entry) entry OnBinary.place π c.2) w c.1) {} (won strong) (onCalls x quick D A) := by
  refine E_mono _ fun π => ?_
  unfold valueAt
  refine Rat.le_trans (Skel.le_of_eq' (E_under _ _ ind).symm) (Rat.le_trans ?_ (Skel.le_of_eq' (E_under _ _ ind)))
  generalize hO : sponge π = O
  simp only [Scheme.forge, scheme, onCalls, via, step, Skel.Prog.map, Skel.Prog.bind, bind_assoc', under_coin]
  refine E_mono _ fun ξ => ?_
  have f : Fit .keygen [[], [], [], bytesOf ξ] := ⟨_, rfl, Join.seed_bytes ξ⟩
  obtain ⟨l, b, c⟩ := replies_on π ok f (Nat.zero_le _)
  obtain ⟨r, a, _, e⟩ := OnProgram.keygen_is O _ f
  have fit := (Join.fine_marks fine O f).2 rfl
  rw [hO] at b c
  rw [← c] at fit
  replace c : reply l = r.getD ([], []) := by rw [c, show Lang.marks O (entry .keygen) _ = _ from e, Join.reply_append]; rfl
  have pos : ∀ T : Orc Bool, 0 ≤ (under O T).E ind := fun T => Skel.Dist.E_nonneg _ Skel.ind_nonneg
  rw [under_bind O (Fips.keyGen _), gives_under a, under_bind O (resultsOn ..), gives_under b]
  simp only [Sum.elim_inl, said_see, ← c]
  generalize reply l = k at fit
  obtain ⟨pk, sk⟩ := k
  have hA := hA pk
  generalize A pk = T at hA
  by_cases e : pk = []
  · subst e
    refine Rat.le_trans ?_ (pos _)
    rw [under_bind]
    refine Skel.Dist.E_le_const _ Rat.le_refl fun z _ => Skel.le_of_eq' ?_
    split <;> simp [verify_key, Skel.Prog.bind, under_ret]
  generalize hw : World.mk _ _ _ _ _ = w
  have k : w.keys[0]? = some (pk, sk) := by rw [← hw]; rfl
  have ex : w.exposed = [] := by rw [← hw]
  have lg : w.log = ([] : List (Octets × Bytes)).map fun e => (0, false, e.1.nat, e.2) := by rw [← hw]; rfl
  generalize ([] : List (Octets × Bytes)) = L at lg
  clear hw
  induction T generalizing w L with
  | ret o =>
    simp only [given, rest, via, Skel.Prog.bind]
    split
    · rename_i h
      obtain ⟨v, g⟩ := (verify_noCoin pk o.1.nat o.2).gives O
      have p : (w.keys.getD 0 ([], [])).1 = pk := by rw [List.getD_eq_getElem?_getD, k]; rfl
      have z := verdict O strong 0 o.1 (octets o.2) w _ _ v (Lang.hash_gives ..) (Lang.hash_gives ..) (p ▸ (nat_octets h).symm ▸ g)
      refine Rat.le_trans ?_ (Skel.le_of_eq' (gives_under z _).symm)
      rw [bind_assoc', under_bind, gives_under g, Skel.Prog.bind, under_ret]
      by_cases y : fresh strong L o = true ∧ v = some true
      · rw [y.1, decide_eq_true y.2, decide_eq_true (.inr ⟨by rw [y.2]; nofun, by rw [ex]; nofun, fun s m => by
          rw [lg] at m
          rcases m with m | m
          · obtain ⟨u, i, j⟩ := List.mem_map.1 m
            simp only [Prod.mk.injEq, true_and] at j
            exact (nat_octets h).symm ▸ j.2 ▸ (fresh_iff ..).1 y.1 _ (List.mem_map.2 ⟨u, i, rfl⟩) j.1
          · obtain ⟨_, i, j⟩ := List.mem_map.1 m; cases j⟩)]; exact Rat.le_refl
      · rw [show (fresh strong L o && decide (v = some true)) = false by simpa using y]; exact Skel.ind_nonneg _
    · exact Rat.le_trans (Skel.le_of_eq' (by simp [Skel.Prog.bind, under_ret])) (pos _)
  | coin d f ih =>
    simp only [given, rest, via, Skel.Prog.bind, under_coin]
    exact Skel.Dist.E_mono_supp fun b s => ih b (hA b s) w k ex L lg
  | ask q f ih =>
    have go := fun a => ih a ((hA.2 a).mono (Nat.sub_le ..))
    match q with
    | .inr p => exact go _ w k ex L lg
    | .inl M =>
      have hM : M.length ≤ 2 ^ 31 := byContradiction fun n => by have := hA.1; rw [Sum.elim_inl, if_neg n] at this; omega
      simp only [given, rest, via, Scheme.signer, Skel.Prog.bind, bind_assoc', under_coin]
      refine E_mono _ fun rnd => ?_
      have f' : Fit (.sign quick false) [[], M.nat, sk, bytesOf rnd] := ⟨_, _, _, rfl, IsBytes.nat M, (fit e).1, (fit e).2, Join.seed_bytes rnd⟩
      obtain ⟨l', b', c'⟩ := replies_on π ok f' (by rw [Octets.nat, List.length_map]; omega)
      obtain ⟨r', a', _, e'⟩ := OnProgram.sign_is O quick false _ _ _ f'
      replace a' : Gives O (Fips.sign sk M.nat (bytesOf rnd)) r' := a'
      rw [hO] at b' c'
      replace c' : (reply l').1 = r'.getD [] := by rw [c', e', Join.reply_append]; rfl
      rw [k]
      obtain ⟨_, _, rfl⟩ := List.exists_cons_of_ne_nil e
      simp only [bind_assoc', Skel.Prog.bind]
      rw [under_bind O (Fips.sign ..), gives_under a', under_bind O (resultsOn ..), gives_under b']
      have := go (.inl (r'.getD [])) ⟨w.seeds, w.keys, (0, false, M.nat, (reply l').1) :: w.log, w.exposed, w.fault || l'.any (·.isFault)⟩ k ex
        ((M, r'.getD []) :: L) (by rw [lg, c']; rfl)
      simp only [Sum.elim_inl, Sum.elim_inr, id, said_see, c'] at this ⊢
      exact this

end Games.N000007
