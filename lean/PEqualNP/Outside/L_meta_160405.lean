import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160405_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [6, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_160405_aux

theorem PEqualNP.Outside.L_meta_160405 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17063197810126268416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_160405_aux.witness, PEqualNP.Outside.L_meta_160405_aux.basis, by decide, ?_⟩
  decide +kernel
