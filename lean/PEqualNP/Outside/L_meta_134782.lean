import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_134782_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [7, 12]⟩,
    ⟨.and, [12, 13]⟩], 14⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_134782_aux

theorem PEqualNP.Outside.L_meta_134782 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧ C.size ≤ 9 ∧
  ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (9223230202002210816 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  refine ⟨PEqualNP.Outside.L_meta_134782_aux.witness, PEqualNP.Outside.L_meta_134782_aux.basis, by decide, by decide, ?_⟩
  decide +kernel
