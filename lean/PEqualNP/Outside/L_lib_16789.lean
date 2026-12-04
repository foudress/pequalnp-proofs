import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16789_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 12]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.or, [13, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16789_aux

theorem PEqualNP.Outside.L_lib_16789 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8642539558180809964 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16789_aux.witness, PEqualNP.Outside.L_lib_16789_aux.basis, by decide, ?_⟩
  decide +kernel
