import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16616_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [8, 14]⟩,
    ⟨.and, [12, 15]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16616_aux

theorem PEqualNP.Outside.L_lib_16616 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13848850560820786485 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_16616_aux.witness, PEqualNP.Outside.L_lib_16616_aux.basis, by decide, ?_⟩
  decide +kernel
