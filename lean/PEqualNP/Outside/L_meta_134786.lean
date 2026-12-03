import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_134786_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.or, [7, 13]⟩], 14⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_134786_aux

theorem PEqualNP.Outside.L_meta_134786 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧ C.size ≤ 10 ∧
  ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (18377782339276164096 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  refine ⟨PEqualNP.Outside.L_meta_134786_aux.witness, PEqualNP.Outside.L_meta_134786_aux.basis, by decide, by decide, ?_⟩
  decide +kernel
