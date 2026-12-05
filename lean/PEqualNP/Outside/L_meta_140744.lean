import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140744_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [9, 1]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140744_aux

theorem PEqualNP.Outside.L_meta_140744 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17072245467972947148 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_140744_aux.witness, PEqualNP.Outside.L_meta_140744_aux.basis, by decide, ?_⟩
  decide +kernel
