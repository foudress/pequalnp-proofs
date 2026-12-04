import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16729_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.not, [2]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [1, 12]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16729_aux

theorem PEqualNP.Outside.L_lib_16729 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2097865159411059950 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16729_aux.witness, PEqualNP.Outside.L_lib_16729_aux.basis, by decide, ?_⟩
  decide +kernel
