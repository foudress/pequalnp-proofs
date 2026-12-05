import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150724_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [9, 1]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150724_aux

theorem PEqualNP.Outside.L_meta_150724 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15910334355760532684 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_150724_aux.witness, PEqualNP.Outside.L_meta_150724_aux.basis, by decide, ?_⟩
  decide +kernel
