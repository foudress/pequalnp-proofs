import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148409_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.or, [9, 6]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148409_aux

theorem PEqualNP.Outside.L_meta_148409 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281472972423167 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148409_aux.witness, PEqualNP.Outside.L_meta_148409_aux.basis, by decide, ?_⟩
  decide +kernel
