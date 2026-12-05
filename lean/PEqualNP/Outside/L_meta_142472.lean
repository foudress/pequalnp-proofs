import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142472_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.or, [9, 0]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142472_aux

theorem PEqualNP.Outside.L_meta_142472 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297917343403256490 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_142472_aux.witness, PEqualNP.Outside.L_meta_142472_aux.basis, by decide, ?_⟩
  decide +kernel
