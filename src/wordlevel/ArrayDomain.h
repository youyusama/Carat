#pragma once

#include <cstddef>
#include <cstdint>
#include <limits>
#include <string>

namespace car::arrays {

inline bool AtCapacity(size_t count, uint32_t width) {
    return width < std::numeric_limits<size_t>::digits && count >= (size_t{1} << width);
}

// Addresses are MSB-first strings, including indices wider than a machine word.
inline bool NextAddress(std::string &bits) {
    for (auto it = bits.rbegin(); it != bits.rend(); ++it) {
        if (*it == '0') {
            *it = '1';
            return true;
        }
        *it = '0';
    }
    return false;
}

} // namespace car::arrays
