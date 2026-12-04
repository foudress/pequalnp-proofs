import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16812_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [16, 14]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16812_aux

theorem PEqualNP.Outside.L_lib_16812 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13310441684239646780 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16812_aux.witness, PEqualNP.Outside.L_lib_16812_aux.basis, by decide, ?_⟩
  decide +kernel
