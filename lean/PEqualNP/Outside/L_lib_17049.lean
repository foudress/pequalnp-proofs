import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17049_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17049_aux

theorem PEqualNP.Outside.L_lib_17049 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18375716739213142275 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17049_aux.witness, PEqualNP.Outside.L_lib_17049_aux.basis, by decide, ?_⟩
  decide +kernel
