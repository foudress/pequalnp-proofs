import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17092_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [12, 1]⟩,
    ⟨.or, [13, 7]⟩,
    ⟨.or, [4, 14]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17092_aux

theorem PEqualNP.Outside.L_lib_17092 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443272564172365996 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17092_aux.witness, PEqualNP.Outside.L_lib_17092_aux.basis, by decide, ?_⟩
  decide +kernel
