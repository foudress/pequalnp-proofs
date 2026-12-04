import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16723_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [13, 2]⟩,
    ⟨.or, [7, 14]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.or, [9, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16723_aux

theorem PEqualNP.Outside.L_lib_16723 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14843875370929793648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16723_aux.witness, PEqualNP.Outside.L_lib_16723_aux.basis, by decide, ?_⟩
  decide +kernel
