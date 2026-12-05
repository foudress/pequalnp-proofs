import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148029_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [9, 5]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148029_aux

theorem PEqualNP.Outside.L_meta_148029 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835339525963907072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148029_aux.witness, PEqualNP.Outside.L_meta_148029_aux.basis, by decide, ?_⟩
  decide +kernel
