import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147332_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [5, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147332_aux

theorem PEqualNP.Outside.L_meta_147332 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073645653040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147332_aux.witness, PEqualNP.Outside.L_meta_147332_aux.basis, by decide, ?_⟩
  decide +kernel
