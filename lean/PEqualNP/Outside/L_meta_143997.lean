import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143997_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [8, 1]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143997_aux

theorem PEqualNP.Outside.L_meta_143997 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374386239123803340 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_143997_aux.witness, PEqualNP.Outside.L_meta_143997_aux.basis, by decide, ?_⟩
  decide +kernel
