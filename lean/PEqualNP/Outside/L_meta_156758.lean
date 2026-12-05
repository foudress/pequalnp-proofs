import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156758_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156758_aux

theorem PEqualNP.Outside.L_meta_156758 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689560749044137983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_156758_aux.witness, PEqualNP.Outside.L_meta_156758_aux.basis, by decide, ?_⟩
  decide +kernel
