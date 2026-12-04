import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16864_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [11, 3]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [13, 1]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.or, [7, 15]⟩,
    ⟨.and, [12, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16864_aux

theorem PEqualNP.Outside.L_lib_16864 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974375306269010688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16864_aux.witness, PEqualNP.Outside.L_lib_16864_aux.basis, by decide, ?_⟩
  decide +kernel
