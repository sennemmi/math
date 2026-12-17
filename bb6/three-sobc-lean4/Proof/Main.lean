import Entrance
import Closure
/- End-to-end claims. The quantified statement is about raw steps from
   the all-zero tape with actual starting state A, NOT abstract macros. -/
namespace BB

theorem nonhalting (m : Row) : Nonhalts m := by
  have s : ∃ x, Inv x ∧ Entrance m x := by
    cases m
    · exact start59
    · exact start73
    · exact start348
  obtain ⟨x,hx,hstart⟩ := s
  exact nohalt m Inv (closure (Rel m)) x hx hstart

theorem row59 : ∀ n : Nat, (run .r59 n blankStart).s ≠ .stop :=
  nonhalting .r59

theorem row73 : ∀ n : Nat, (run .r73 n blankStart).s ≠ .stop :=
  nonhalting .r73

theorem row348 : ∀ n : Nat, (run .r348 n blankStart).s ≠ .stop :=
  nonhalting .r348

#print axioms row59
#print axioms row73
#print axioms row348
end BB

