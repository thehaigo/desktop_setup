cmake_minimum_required(VERSION 3.22.1)
project(template_app_native LANGUAGES C CXX)


set(CMAKE_ANDROID_STL_TYPE c++_shared)


add_library(app SHARED native-lib.cpp)
target_compile_definitions(app PRIVATE $<$<CONFIG:Debug>:ELIXIRDESKTOP_DEV_STATUS_ENABLED=1>)

set(ANDROID_PROJECT_ROOT "${CMAKE_CURRENT_LIST_DIR}/../../../..")
file(STRINGS "${ANDROID_PROJECT_ROOT}/.desktop-runtime/selection.properties" ANDROID_RUNTIME_SELECTION LIMIT_COUNT 1)
string(REGEX REPLACE "^stage_id=" "" ANDROID_RUNTIME_STAGE_ID "${ANDROID_RUNTIME_SELECTION}")
string(LENGTH "${ANDROID_RUNTIME_STAGE_ID}" ANDROID_RUNTIME_STAGE_ID_LENGTH)
if (NOT ANDROID_RUNTIME_STAGE_ID MATCHES "^[0-9a-f]+$" OR NOT ANDROID_RUNTIME_STAGE_ID_LENGTH EQUAL 64)
    message(FATAL_ERROR "Invalid verified Android runtime selection.")
endif()

set(ANDROID_RUNTIME_STAGE_DIR "${ANDROID_PROJECT_ROOT}/.desktop-runtime/stages/${ANDROID_RUNTIME_STAGE_ID}")
set(ANDROID_RUNTIME_RECEIPT "${ANDROID_RUNTIME_STAGE_DIR}/receipt.properties")
set(ANDROID_RUNTIME_DIR "${ANDROID_RUNTIME_STAGE_DIR}/erlang-libs")
set(LIBERLANG_A "${ANDROID_RUNTIME_DIR}/${ANDROID_ABI}/liberlang.a")

if (NOT EXISTS "${LIBERLANG_A}" OR NOT EXISTS "${ANDROID_RUNTIME_RECEIPT}" OR IS_SYMLINK "${LIBERLANG_A}" OR IS_SYMLINK "${ANDROID_RUNTIME_RECEIPT}")
    message(FATAL_ERROR "Missing ${LIBERLANG_A}. Ensure android-runtime libs are present.")
endif()

file(STRINGS "${ANDROID_RUNTIME_RECEIPT}" ANDROID_RUNTIME_RECEIPT_LINES)
set(ANDROID_RUNTIME_ABI_INDEX "")
foreach(RECEIPT_LINE IN LISTS ANDROID_RUNTIME_RECEIPT_LINES)
    if (RECEIPT_LINE MATCHES "^abi\\.([0-9]+)=${ANDROID_ABI}$")
        if (NOT ANDROID_RUNTIME_ABI_INDEX STREQUAL "")
            message(FATAL_ERROR "Duplicate ${ANDROID_ABI} entry in Android runtime receipt.")
        endif()
        set(ANDROID_RUNTIME_ABI_INDEX "${CMAKE_MATCH_1}")
    endif()
endforeach()
if (ANDROID_RUNTIME_ABI_INDEX STREQUAL "")
    message(FATAL_ERROR "Selected ABI is absent from Android runtime receipt.")
endif()

set(ANDROID_RUNTIME_ARCHIVE_INDEX "")
foreach(RECEIPT_LINE IN LISTS ANDROID_RUNTIME_RECEIPT_LINES)
    if (RECEIPT_LINE MATCHES "^abi\\.${ANDROID_RUNTIME_ABI_INDEX}\\.artifact\\.([0-9]+)\\.path=erlang-libs/${ANDROID_ABI}/liberlang\\.a$")
        if (NOT ANDROID_RUNTIME_ARCHIVE_INDEX STREQUAL "")
            message(FATAL_ERROR "Duplicate liberlang.a receipt entry for ${ANDROID_ABI}.")
        endif()
        set(ANDROID_RUNTIME_ARCHIVE_INDEX "${CMAKE_MATCH_1}")
    endif()
endforeach()
if (ANDROID_RUNTIME_ARCHIVE_INDEX STREQUAL "")
    message(FATAL_ERROR "The selected static runtime is absent from the receipt.")
endif()

set(ANDROID_RUNTIME_ARCHIVE_HASH "")
foreach(RECEIPT_LINE IN LISTS ANDROID_RUNTIME_RECEIPT_LINES)
    if (RECEIPT_LINE MATCHES "^abi\\.${ANDROID_RUNTIME_ABI_INDEX}\\.artifact\\.${ANDROID_RUNTIME_ARCHIVE_INDEX}\\.sha256=([0-9a-f]+)$")
        set(ANDROID_RUNTIME_ARCHIVE_HASH "${CMAKE_MATCH_1}")
    endif()
endforeach()
string(LENGTH "${ANDROID_RUNTIME_ARCHIVE_HASH}" ANDROID_RUNTIME_ARCHIVE_HASH_LENGTH)
if (NOT ANDROID_RUNTIME_ARCHIVE_HASH MATCHES "^[0-9a-f]+$" OR NOT ANDROID_RUNTIME_ARCHIVE_HASH_LENGTH EQUAL 64)
    message(FATAL_ERROR "The selected static runtime hash in the receipt is invalid.")
endif()

file(SHA256 "${LIBERLANG_A}" ANDROID_RUNTIME_SOURCE_HASH)
if (NOT ANDROID_RUNTIME_SOURCE_HASH STREQUAL ANDROID_RUNTIME_ARCHIVE_HASH)
    message(FATAL_ERROR "The selected static runtime no longer matches its receipt.")
endif()

set(VERIFIED_LIBERLANG_A "${CMAKE_CURRENT_BINARY_DIR}/desktop-runtime/${ANDROID_ABI}/liberlang.a")
if (IS_SYMLINK "${VERIFIED_LIBERLANG_A}")
    message(FATAL_ERROR "The generated runtime snapshot path is unsafe.")
endif()
file(MAKE_DIRECTORY "${CMAKE_CURRENT_BINARY_DIR}/desktop-runtime/${ANDROID_ABI}")
file(REMOVE "${VERIFIED_LIBERLANG_A}")
file(COPY_FILE "${LIBERLANG_A}" "${VERIFIED_LIBERLANG_A}")
file(SHA256 "${VERIFIED_LIBERLANG_A}" ANDROID_RUNTIME_SNAPSHOT_HASH)
if (NOT ANDROID_RUNTIME_SNAPSHOT_HASH STREQUAL ANDROID_RUNTIME_ARCHIVE_HASH)
    message(FATAL_ERROR "The copied static runtime snapshot failed receipt verification.")
endif()

add_library(liberlang_static STATIC IMPORTED)
set_target_properties(liberlang_static PROPERTIES IMPORTED_LOCATION "${VERIFIED_LIBERLANG_A}")

# The packaged libei archive already defines ei_MD5* via its md5_dgst.o member.
add_library(liberlang_shared SHARED empty.c)
set_target_properties(liberlang_shared PROPERTIES OUTPUT_NAME "erlang")


set_target_properties(app PROPERTIES OUTPUT_NAME app)


find_library(log-lib log)
find_library(dl-lib dl)


target_link_libraries(
        app
        c++_shared
        ${log-lib}
        ${dl-lib}
        android
)

target_link_libraries(
        liberlang_shared
        -Wl,--whole-archive
        liberlang_static
        -Wl,--no-whole-archive
        c++_shared
        ${log-lib}
        ${dl-lib}
        android
)

add_dependencies(app liberlang_shared)
