import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149170_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [2, 2]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149170_aux

theorem PEqualNP.Outside.L_meta_149170 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (264978007326975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_149170_aux.witness, PEqualNP.Outside.L_meta_149170_aux.basis, by decide, ?_⟩
  decide +kernel
