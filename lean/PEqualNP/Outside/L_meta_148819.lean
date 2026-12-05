import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148819_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 4]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.and, [9, 1]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148819_aux

theorem PEqualNP.Outside.L_meta_148819 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757324890223447244 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_148819_aux.witness, PEqualNP.Outside.L_meta_148819_aux.basis, by decide, ?_⟩
  decide +kernel
