import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149168_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149168_aux

theorem PEqualNP.Outside.L_meta_149168 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16772863 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_149168_aux.witness, PEqualNP.Outside.L_meta_149168_aux.basis, by decide, ?_⟩
  decide +kernel
