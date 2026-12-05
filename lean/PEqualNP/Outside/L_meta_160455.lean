import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160455_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.or, [9, 0]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_160455_aux

theorem PEqualNP.Outside.L_meta_160455 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073624287914 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_160455_aux.witness, PEqualNP.Outside.L_meta_160455_aux.basis, by decide, ?_⟩
  decide +kernel
