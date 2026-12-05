import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143985_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 2]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.and, [4, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143985_aux

theorem PEqualNP.Outside.L_meta_143985 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18410715280977166336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_143985_aux.witness, PEqualNP.Outside.L_meta_143985_aux.basis, by decide, ?_⟩
  decide +kernel
