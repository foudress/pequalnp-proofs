import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16905_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [14, 12]⟩,
    ⟨.or, [15, 13]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16905_aux

theorem PEqualNP.Outside.L_lib_16905 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2242538730860517880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_16905_aux.witness, PEqualNP.Outside.L_lib_16905_aux.basis, by decide, ?_⟩
  decide +kernel
