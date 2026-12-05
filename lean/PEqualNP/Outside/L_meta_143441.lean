import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143441_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 3]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [8, 5]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143441_aux

theorem PEqualNP.Outside.L_meta_143441 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069414649600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_143441_aux.witness, PEqualNP.Outside.L_meta_143441_aux.basis, by decide, ?_⟩
  decide +kernel
