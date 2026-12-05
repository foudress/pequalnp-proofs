import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143638_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143638_aux

theorem PEqualNP.Outside.L_meta_143638 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13511005040541696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_143638_aux.witness, PEqualNP.Outside.L_meta_143638_aux.basis, by decide, ?_⟩
  decide +kernel
