import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17213_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.and, [11, 10]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [14, 10]⟩,
    ⟨.or, [7, 15]⟩,
    ⟨.and, [16, 13]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17213_aux

theorem PEqualNP.Outside.L_lib_17213 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2178315783903431680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17213_aux.witness, PEqualNP.Outside.L_lib_17213_aux.basis, by decide, ?_⟩
  decide +kernel
