import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_134784_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.and, [12, 6]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [11, 14]⟩], 15⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_134784_aux

theorem PEqualNP.Outside.L_meta_134784 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧ C.size ≤ 10 ∧
  ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (1530965759012831274 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  refine ⟨PEqualNP.Outside.L_meta_134784_aux.witness, PEqualNP.Outside.L_meta_134784_aux.basis, by decide, by decide, ?_⟩
  decide +kernel
