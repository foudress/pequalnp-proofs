import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143360_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [8, 1]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143360_aux

theorem PEqualNP.Outside.L_meta_143360 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229723554923736268 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_143360_aux.witness, PEqualNP.Outside.L_meta_143360_aux.basis, by decide, ?_⟩
  decide +kernel
