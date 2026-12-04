import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16604_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.and, [13, 10]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16604_aux

theorem PEqualNP.Outside.L_lib_16604 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10064141825325365247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16604_aux.witness, PEqualNP.Outside.L_lib_16604_aux.basis, by decide, ?_⟩
  decide +kernel
