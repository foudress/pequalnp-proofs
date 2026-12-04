import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16746_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [15, 12]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16746_aux

theorem PEqualNP.Outside.L_lib_16746 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927606859714265087 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_16746_aux.witness, PEqualNP.Outside.L_lib_16746_aux.basis, by decide, ?_⟩
  decide +kernel
