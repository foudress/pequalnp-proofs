import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148618_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148618_aux

theorem PEqualNP.Outside.L_meta_148618 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17289301308298227663 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_148618_aux.witness, PEqualNP.Outside.L_meta_148618_aux.basis, by decide, ?_⟩
  decide +kernel
