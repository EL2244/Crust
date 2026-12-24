import AnyHardCode.Calculus.Lines
import AnyHardCode.Protocol.Lengths
import AnyHardCode.Protocol.Staircase
import Shared.Complexity.Math.F2

/-! # A refutation is a staircase

The parties keep to the secrets `0` and `1`, and they mark all data with the number of the round. -/

noncomputable section
namespace AnyHardCode.Stairs
open Complexity

variable {F : Type} [Field F] [Fintype F] [Coded F] {A B : Line F}

/-- The same data, for an equal line. -/
def transfer (h : A = B) (y : A.Data) : B.Data := h ▸ y

theorem enc_transfer (h : A = B) (y : A.Data) : enc (transfer h y) = enc y := by subst h; rfl

theorem holds_transfer (h : A = B) {v : F} {y : A.Data} (holds : A.Holds v y) : B.Holds v (transfer h y) := by
  subst h; exact holds

/-- The second part of a pair whose first part is known. -/
def untag {J : Type} {X : J → Type} (x : Σ j, X j) {j : J} (h : x.1 = j) : X j := h ▸ x.2

theorem enc_untag {J : Type} {X : J → Type} [∀ j, Coded (X j)] (x : Σ j, X j) {j : J} (h : x.1 = j) :
    enc (untag x h) = enc x.2 := by subst h; rfl

variable (d : A ⊢ Line.clear F)

/-- The mark for line `j`. -/
def level (j : ℕ) : Fin (d.length + 1) := ⟨min j d.length, by omega⟩

abbrev Data : Type := Σ j : Fin (d.length + 1), (d.round j).premise.Data
abbrev Memo : Type := Σ j : Fin (d.length + 1), (d.round j).Memo
abbrev Request : Type := Σ j : Fin (d.length + 1), (d.round j).Request
abbrev Reply : Type := Σ j : Fin (d.length + 1), (d.round j).Reply

theorem first_line : A = (d.round (level d 0)).premise := by simp [level, d.first]

theorem next_line (j : Fin (d.length + 1)) : (d.round j).conclusion = (d.round (level d (j + 1))).premise := by
  show _ = (d.round (min (j + 1) d.length)).premise
  rcases Nat.le_total (j + 1) d.length with h | h
  · rw [d.linked, Nat.min_eq_left h]
  · rw [d.linked, Nat.min_eq_right h, d.done _ h, d.done _ le_rfl]

/-- A writing for the first line, with its mark. -/
def enter (y : A.Data) : Data d := ⟨level d 0, transfer (first_line d) y⟩

/-- Bob holds line `j` with the value `v`. -/
structure Holds (j : ℕ) (v : F2) (y : Data d) : Prop where
  mark : y.1 = level d j
  value : (d.round y.1).premise.Holds v.val y.2

/-- The request of kind `u` in round `j`. -/
def ask (j : ℕ) (u : F2) : Law (Memo d × Request d) :=
  ((d.round (level d j)).ask u.val).map fun r => (⟨level d j, r.1⟩, ⟨level d j, r.2⟩)

/-- Before he relays, Bob may replace the value `v` by `1 - v`. -/
def relay (u : F2) (y : Data d) : Law (Request d) :=
  ((d.round y.1).premise.rewrite (if u = 1 then -1 else 1) u.val y.2).bind fun y' =>
    ((d.round y.1).relay y').map fun q => ⟨y.1, q⟩

/-- Alice's reply for the secret `s`. -/
def reply (s : F2) (q : Request d) : Law (Reply d) := ((d.round q.1).reply (decide (s = 1)) 0 q.2).map fun r => ⟨q.1, r⟩

/-- Bob turns the reply into a writing for the next line. (The two marks always agree in a session.) -/
def read (memo : Memo d) (r : Reply d) : Law (Data d) :=
  if h : r.1 = memo.1 then
    ((d.round memo.1).read memo.2 (untag r h)).map fun y => ⟨level d (memo.1 + 1), transfer (next_line d memo.1) y⟩
  else (A.write 0).map fun y => enter d y

/-- The last line is written in the clear. -/
def bottom (y : Data d) : F2 := if encode y.2 = encode (1 : F) then 1 else 0

section
variable {d} {j : ℕ} {r : Memo d × Request d} {v : F2} {y : Data d}

theorem hide (h : r ∈ (ask d j 0).support) (s : F2) : reply d s r.2 = reply d 0 r.2 := by
  obtain ⟨⟨memo, q⟩, asked, rfl⟩ := Law.mem_support_map.1 h
  rcases F2.eq_zero_or_one s with rfl | rfl
  · rfl
  · simp [reply, (d.round (level d j)).hide asked]

theorem hold {s : F2} {answer : Reply d} (h : r ∈ (ask d j 1).support) (replied : answer ∈ (reply d s r.2).support)
    (received : y ∈ (read d r.1 answer).support) : Holds d (j + 1) s y := by
  obtain ⟨⟨memo, q⟩, asked, rfl⟩ := Law.mem_support_map.1 h
  obtain ⟨r, hr, rfl⟩ := Law.mem_support_map.1 replied
  rw [read, dite_eq_left rfl, Law.mem_support_map] at received
  obtain ⟨y, hy, rfl⟩ := received
  have sent : r ∈ ((d.round (level d j)).reply false s.val q).support := by
    rcases F2.eq_zero_or_one s with rfl | rfl <;> simpa [(d.round (level d j)).hide asked, ZMod.val_one] using hr
  exact ⟨Fin.ext (by simp only [level]; omega),
    holds_transfer (next_line d (level d j)) ((d.round (level d j)).hold asked s.val r sent y hy)⟩

theorem relay_eq (h : Holds d j v y) (u : F2) : relay d u y = (ask d j (u + v)).map Prod.snd := by
  have sum : (if u = 1 then -1 else 1) * v.val + u.val = ((u + v).val : F) := by
    rcases F2.eq_zero_or_one u with rfl | rfl <;> rcases F2.eq_zero_or_one v with rfl | rfl <;> simp [CharTwo.add_self_eq_zero]
  rw [relay, Line.rewrite_eq _ h.value, sum, ask, ← h.mark,
    Law.bind_congr_support _ (g := fun _ => ((d.round y.1).ask (u + v).val).map fun r => (⟨y.1, r.2⟩ : Request d))
      fun _ holds => by rw [(d.round y.1).relay_eq holds, Law.map_map], Law.bind_const, Law.map_map]

theorem bottom_eq (h : Holds d d.length v y) : bottom d y = v := by
  have last (L : Line F) (clear : L = Line.clear F) : ∀ y : L.Data, L.Holds v.val y → encode y = encode (v.val : F) := by
    subst clear
    exact fun (y : F) mem => congrArg encode (Finset.mem_singleton.1 (Law.support_pure (v.val : F) ▸ mem))
  rw [bottom, last _ (by rw [h.mark, d.done _ (by simp [level])]; rfl) y.2 h.value]
  rcases F2.eq_zero_or_one v with rfl | rfl <;> simp [ZMod.val_one, encode_injective.eq_iff]

end

/-- The staircase of a derivation of the false line. -/
def staircase : Staircase d.length (Data d) (Memo d) (Request d) (Reply d) where
  Holds := Holds d
  top v := (A.write v.val).map fun y => enter d y
  ask := ask d
  relay := relay d
  reply := reply d
  read := read d
  bottom := bottom d
  top_holds h := by
    obtain ⟨y, hy, rfl⟩ := Law.mem_support_map.1 h
    exact ⟨rfl, holds_transfer (first_line d) hy⟩
  hide := hide
  hold := hold
  relay_eq := relay_eq
  bottom_eq := bottom_eq

theorem top_eq (v : F2) : (staircase d).top v = (A.write v.val).map (enter d) := rfl

theorem fits : (staircase d).Fits (width A.Data + (2 * d.length + 2)) fun j => (d.round j).size + (4 * d.length + 4) := by
  refine ⟨fun v y h => ?_, fun j u s x h => ?_⟩
  · obtain ⟨y, -, rfl⟩ := Law.mem_support_map.1 h
    have same : codeLength (enter d y).2 = codeLength y := congrArg (·.word.length) (enc_transfer _ y)
    have := codeLength_le_width y
    have := Length.fin (enter d y).1
    rw [Length.sigma]
    omega
  · obtain ⟨_, asked, h⟩ := Law.mem_support_bind.1 h
    obtain ⟨⟨memo, q⟩, -, rfl⟩ := Law.mem_support_map.1 asked
    obtain ⟨_, replied, rfl⟩ := Law.mem_support_map.1 h
    obtain ⟨r, -, rfl⟩ := Law.mem_support_map.1 replied
    have size : codeLength q + codeLength r ≤ (d.round j).size :=
      (Nat.add_le_add (codeLength_le_width q) (codeLength_le_width r)).trans_eq
        (congrArg (fun j => (d.round j).size) (Nat.min_eq_left j.2.le))
    have := Length.fin (level d j)
    simp only [Length.sigma] at size ⊢
    omega

end AnyHardCode.Stairs
