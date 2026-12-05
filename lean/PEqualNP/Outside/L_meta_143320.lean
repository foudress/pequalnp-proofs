import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143320_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [3, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143320_aux

theorem PEqualNP.Outside.L_meta_143320 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374959162833565696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_143320_aux.witness, PEqualNP.Outside.L_meta_143320_aux.basis, by decide, ?_⟩
  decide +kernel
