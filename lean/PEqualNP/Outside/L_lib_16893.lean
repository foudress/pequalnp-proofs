import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16893_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [13, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16893_aux

theorem PEqualNP.Outside.L_lib_16893 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9910640484429267712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16893_aux.witness, PEqualNP.Outside.L_lib_16893_aux.basis, by decide, ?_⟩
  decide +kernel
