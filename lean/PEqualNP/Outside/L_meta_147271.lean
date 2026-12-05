import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147271_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147271_aux

theorem PEqualNP.Outside.L_meta_147271 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1225072923631441237 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_147271_aux.witness, PEqualNP.Outside.L_meta_147271_aux.basis, by decide, ?_⟩
  decide +kernel
